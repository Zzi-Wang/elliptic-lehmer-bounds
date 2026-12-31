import Bogomolov.GeoTanPairChange
import Bogomolov.GeoTanRationalFibre

/-! A closed graph has a unique image point after extending to any
algebraically closed field. The uniqueness is inherited from the
original pointwise graph equation on germs. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I A F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}
    {σ : F →+* L} (B : GeoExtension σ l) [AddCommGroup A] [Finite I]
    {P : A → I → F} (H : KummerPresentation P)

omit [Finite I] in
theorem GeoExtension.lift_map (f : MvPolynomial I F) :
    MvPolynomial.map B.lift (MvPolynomial.map σ f) =
      MvPolynomial.map (geoConst (l : Filter Y)) f := by
  have hh : B.lift.comp σ = geoConst (l : Filter Y) := RingHom.ext B.eq_const
  rw [MvPolynomial.map_map,hh]

theorem GeoExtension.pair_lift (x : B.points H) (v : GeoGerm l A) :
    ∃ a : GeoGerm l F, a ≠ 0 ∧
      (fun k : I × I => B.lift (B.coords H x k.1) * geoPoint P v k.2) =
        a • geoPoint (segreSquare P) (Germ.map₂ Prod.mk x.val v) := by
  obtain ⟨a,ha,he⟩ := B.coords_over H x
  refine ⟨a,ha,?_⟩
  funext k
  have hu : B.lift (B.coords H x k.1) = a * geoPoint P x.val k.1 := congrFun he _
  have h (y z : GeoGerm l A) :
      geoPoint (segreSquare P) (Germ.map₂ Prod.mk y z) k =
        geoPoint P y k.1 * geoPoint P z k.2 := by
    induction y,z using Germ.inductionOn₂
    rfl
  rw [hu,Pi.smul_apply,smul_eq_mul,h,mul_assoc]

variable [IsAlgClosed L]

theorem GeoExtension.specialize_pair {T : Set (A × A)}
    (hT : @IsClosed _ (zariski (segreSquare P)) T)
    (x : B.points H) (v : GeoGerm l A)
    (hv : Germ.LiftPred (· ∈ T) (Germ.map₂ Prod.mk x.val v)) :
    ∃ y : B.points H, (x,y) ∈ B.relation H T := by
  obtain ⟨w,hw,h⟩ := geo_projective_specialize B.lift (geoPoint_ne H v)
  have hw' (f) (hf : f ∈ equations P) : eval w (MvPolynomial.map σ f) = 0 := by
    obtain ⟨⟨n,hn⟩,he⟩ := hf
    apply h _ _ (hn.map σ)
    rw [B.lift_map]
    let _ := zariski P
    exact (geo_germ_locus v isClosed_univ).mp
      (by induction v using Germ.inductionOn; exact Germ.liftPred_coe.mpr (Eventually.of_forall
        (fun _ => trivial))) f ⟨⟨n,hn⟩,fun _ => he _⟩
  obtain ⟨y,c,hc,he⟩ := B.representative H w hw hw'
  refine ⟨y,?_⟩
  rw [GeoExtension.relation,geo_scalar_closure (B.embedPair_coords H)]
  intro f hf
  obtain ⟨n,hn⟩ := hf.1
  have hf' := (geo_germ_locus _ hT).mp hv f hf
  obtain ⟨a,ha,ha'⟩ := B.pair_lift H x v
  have hpair := geo_specialize_segre B.lift h (B.coords H x) (hn.map σ)
    (by rw [ha',B.lift_map,(hn.map _).eval_smul,hf',mul_zero])
  have hscale : (fun k : I × I => B.coords H x k.1 * w k.2) =
      c • segreSquare (B.coords H) (x,y) := by
    funext k
    simp only [he,Pi.smul_apply,smul_eq_mul,segreSquare,segre]
    ring
  rw [hscale,(hn.map _).eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ hc)] at hpair
  exact hpair

theorem GeoExtension.map_over {u : A →+ A}
    (hu : @IsClosed _ (zariski (segreSquare P)) u.graph) (x : B.points H) :
    Germ.map u x.val ∈ B.points H := by
  have hg (v : GeoGerm l A) :
      Germ.LiftPred (· ∈ u.graph) (Germ.map₂ Prod.mk v (Germ.map u v)) := by
    induction v using Germ.inductionOn
    exact Germ.liftPred_coe.mpr (Eventually.of_forall fun _ => AddMonoidHom.mem_graph.mpr rfl)
  obtain ⟨y,hy⟩ := B.specialize_pair H hu x _ (hg x.val)
  rw [(B.relation_graph H hu x y).mp hy]
  exact y.prop

end
end Bogomolov