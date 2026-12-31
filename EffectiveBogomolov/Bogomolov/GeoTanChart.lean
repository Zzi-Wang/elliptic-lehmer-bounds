import Bogomolov.GeoTanPropagation
import Bogomolov.GeoTanTopology

/-! Coordinates for a regular point on an embedded complex variety.
The model vector space is the translated tangent plane itself. A
linear lift chooses the representative whose pivot component is zero. -/
namespace Bogomolov
open Set Filter MvPolynomial Module
open scoped Topology
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {S : Set A} {x : A} {H : KummerPresentation P}

structure GeoChart (H : KummerPresentation P) (S : Set A) (x : A) where
  point : x ∈ S
  normal : GeoNormal (locusIdeal P S) (P x) (H.entry x)
  stable : normal.Stable

theorem geo_chart_exists (H : KummerPresentation P)
    (hs : @IsIrreducible _ (zariski P) S) (hS : @IsClosed _ (zariski P) S)
    (hx : x ∈ geoRegular P S) : Nonempty (GeoChart H S x) := by
  obtain ⟨N⟩ := geo_normal_exists _ (geoAffineTangent_radial (P := P) hx.1) (H.entry_ne x)
  exact ⟨⟨hx.1,N,geo_stable H.closed H.nonzero hs hS hx N⟩⟩

def geoAmbientChart (D : PolarizedModel P) (x : A) :
    GeoChart D.toKummerPresentation univ x := by
  let _ := zariski P
  exact Classical.choice (geo_chart_exists _ D.integral isClosed_univ
    (by rw [geo_ambient_regular D]; exact mem_univ _))

def geoRegularChart (D : PolarizedModel P) (hs : IntegralProper P S)
    (hx : x ∈ geoRegular P S) : GeoChart D.toKummerPresentation S x :=
  Classical.choice (geo_chart_exists _ hs.integral hs.closed hx)

variable (C : GeoChart H S x)

def GeoChart.coord : (I → ℂ) →ₗ[ℂ] geoTangent H S x :=
  ((geoInvariant H x).comp C.normal.π).codRestrict (geoTangent H S x)
    (fun z => ⟨_,C.normal.mem z,rfl⟩)

theorem GeoChart.coord_val (z : I → ℂ) :
    (C.coord z).val = geoInvariant H x (C.normal.π z) := rfl

theorem GeoChart.coord_center : C.coord (P x) = 0 := by
  apply Subtype.ext
  rw [C.coord_val,C.normal.fixes _ (geoAffineTangent_radial C.point)]
  exact (show geoInvariant H x (P x) = 0 by simpa using geoInvariant_radial H x 1)

include C in
theorem GeoChart.lift_exists (v : geoTangent H S x) :
    ∃ u ∈ geoAffineTangent (locusIdeal P S) (P x),
      u (H.entry x) = 0 ∧ geoInvariant H x u = v.val := by
  obtain ⟨w,hw,he⟩ := v.prop
  let a := w (H.entry x) / P x (H.entry x)
  refine ⟨w - a • P x,Submodule.sub_mem _ hw
    (Submodule.smul_mem _ _ (geoAffineTangent_radial C.point)),?_,?_⟩
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (H.entry_ne x),sub_self]
  · rw [map_sub,geoInvariant_radial,sub_zero,he]

include C in
theorem GeoChart.lift_unique {v w : I → ℂ}
    (hv : v ∈ geoAffineTangent (locusIdeal P S) (P x))
    (hw : w ∈ geoAffineTangent (locusIdeal P S) (P x))
    (hi : v (H.entry x) = w (H.entry x)) (he : geoInvariant H x v = geoInvariant H x w) :
    v = w := by
  have hz : v-w ∈ geoAffineTangent (locusIdeal P S) (P x) ⊓ LinearMap.ker (geoInvariant H x) :=
    ⟨Submodule.sub_mem _ hv hw,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  rw [geoInvariant_ker H C.point,Submodule.mem_span_singleton] at hz
  obtain ⟨a,ha⟩ := hz
  have he' := congrFun ha (H.entry x)
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hi,sub_self,mul_eq_zero] at he'
  rw [he'.resolve_right (H.entry_ne x),zero_smul] at ha
  exact sub_eq_zero.mp ha.symm

def GeoChart.lift : geoTangent H S x →ₗ[ℂ] (I → ℂ) := by
  choose u hu h0 he using C.lift_exists
  refine ⟨⟨u,?_⟩,?_⟩
  · intro a b
    refine C.lift_unique (hu _) (Submodule.add_mem _ (hu _) (hu _)) ?_ ?_
    · rw [Pi.add_apply,h0,h0,h0,zero_add]
    · rw [map_add,he,he,he]
      rfl
  · intro a b
    change u (a • b) = a • u b
    refine C.lift_unique (hu _) (Submodule.smul_mem _ _ (hu _)) ?_ ?_
    · rw [Pi.smul_apply,h0,h0,smul_zero]
    · rw [map_smul,he,he]
      rfl

theorem GeoChart.lift_mem (u : geoTangent H S x) :
    C.lift u ∈ geoAffineTangent (locusIdeal P S) (P x) :=
  (C.lift_exists u).choose_spec.1

theorem GeoChart.lift_pivot (u : geoTangent H S x) : C.lift u (H.entry x) = 0 :=
  (C.lift_exists u).choose_spec.2.1

theorem GeoChart.lift_velocity (u : geoTangent H S x) :
    geoInvariant H x (C.lift u) = u.val := (C.lift_exists u).choose_spec.2.2

theorem GeoChart.coord_lift (u : geoTangent H S x) : C.coord (C.lift u) = u := by
  apply Subtype.ext
  rw [C.coord_val,C.normal.fixes _ (C.lift_mem u),C.lift_velocity]

theorem GeoChart.lift_coord {z : I → ℂ} (hz : z (H.entry x) = P x (H.entry x)) :
    P x + C.lift (C.coord z) = C.normal.π z := by
  refine C.lift_unique (Submodule.add_mem _ (geoAffineTangent_radial C.point) (C.lift_mem _))
    (C.normal.mem _) ?_ ?_
  · rw [Pi.add_apply,C.lift_pivot,C.normal.pivot,hz,add_zero]
  · rw [map_add,C.lift_velocity,C.coord_val]
    have h : geoInvariant H x (P x) = 0 := by simpa using geoInvariant_radial H x 1
    rw [h,zero_add]

end
end Bogomolov
