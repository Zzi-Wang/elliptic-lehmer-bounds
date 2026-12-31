import Bogomolov.GeoTanLiftDerivative
import Bogomolov.GeoTanEuclidean

/-! Regular points in the Euclidean cover have honest embedded
analytic charts. Their differential at the centre is the isometric
inclusion of the prescribed tangent subspace, for any inner product
on the real tangent coordinates. -/
namespace Bogomolov
open Set Filter Topology Module
noncomputable section
variable {I A E : Type*} [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set A} {x : A}
    (H : KummerPresentation P) (e : geoLie H ≃ₗ[ℝ] E)

def geoPlaneCoord (S : Set A) (x : A) :
    geoPlane H e S x →ₗ[ℝ] geoTangent H S x where
  toFun u := ⟨(e.symm u.val).val,(geoPlane_iff H e).mp u.prop⟩
  map_add' u v := by apply Subtype.ext; simp
  map_smul' c u := by apply Subtype.ext; simp

def geoPlaneVector (hx : x ∈ S) :
    geoTangent H S x →ₗ[ℝ] geoPlane H e S x where
  toFun v :=
    let w := (⟨v.val,geoTangent_le H hx v.prop⟩ : geoLie H)
    ⟨e w,(geoPlane_iff H e).mpr (by rw [e.symm_apply_apply]; exact v.prop)⟩
  map_add' u v := by
    apply Subtype.ext
    exact map_add e (⟨u.val,geoTangent_le H hx u.prop⟩ : geoLie H)
      ⟨v.val,geoTangent_le H hx v.prop⟩
  map_smul' c u := by
    apply Subtype.ext
    exact map_smul e c (⟨u.val,geoTangent_le H hx u.prop⟩ : geoLie H)

theorem geoPlaneCoord_vector (hx : x ∈ S) (v : geoTangent H S x) :
    geoPlaneCoord H e S x (geoPlaneVector H e hx v) = v := by
  apply Subtype.ext
  exact congrArg (fun z : geoLie H => z.val) (e.symm_apply_apply (⟨v.val,geoTangent_le H hx v.prop⟩ : geoLie H))

variable [Fintype I] [DecidableEq I] [FiniteDimensional ℝ E]
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (C : GeoChart D.toKummerPresentation S x)

def GeoChart.graph (a : E) (u : geoPlane D.toKummerPresentation e S x) :=
  a + e (C.inLie D (geoPlaneCoord _ e S x u))

omit [FiniteDimensional ℝ E] in
theorem GeoChart.graph_zero (a : E) : C.graph D e a 0 = a := by
  rw [GeoChart.graph,map_zero,C.inLie_zero,map_zero,add_zero]

theorem GeoChart.graph_analytic (a : E) : AnalyticAt ℝ (C.graph D e a) 0 := by
  let W := geoPlaneCoord D.toKummerPresentation e S x
  have h₁ : AnalyticAt ℝ (C.inLie D ∘ W) 0 :=
    (C.inLie_analytic D).restrictScalars.comp_of_eq
      (W.toContinuousLinearMap.analyticAt 0) (map_zero _)
  exact analyticAt_const.fun_add ((e.toContinuousLinearEquiv.analyticAt _).comp h₁)

theorem GeoChart.graph_derivative (a : E) :
    HasStrictFDerivAt (C.graph D e a) (geoPlane D.toKummerPresentation e S x).subtypeL 0 := by
  let W := (geoPlaneCoord D.toKummerPresentation e S x).toContinuousLinearMap
  have h := (C.inLie_derivative D).restrictScalars ℝ
  have h' : HasStrictFDerivAt (C.inLie D) ((C.inclusion D).restrictScalars ℝ) (W 0) := by
    rw [map_zero]
    exact h
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have he : L.comp (((C.inclusion D).restrictScalars ℝ).comp W) =
      (geoPlane D.toKummerPresentation e S x).subtypeL := by
    apply ContinuousLinearMap.ext
    intro u
    exact e.apply_symm_apply u.val
  rw [← he]
  exact (L.hasStrictFDerivAt.comp 0 (h'.comp 0 W.hasStrictFDerivAt)).const_add a

theorem GeoChart.graph_mem (hs : @IsClosed _ (zariski P) S)
    {a : E} (ha : geoUniform D e a = x) :
    ∀ᶠ u in 𝓝 0, C.graph D e a u ∈ geoPeriodicLift D e S := by
  let W := geoPlaneCoord D.toKummerPresentation e S x
  have ht : Tendsto W (𝓝 0) (𝓝 0) := by
    simpa using (W.continuous_of_finiteDimensional.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (C.inLie_lift_mem D hs (a := e.symm a) ha)] with u hu
  rw [geoPeriodicLift,mem_preimage,GeoChart.graph,geoUniform_apply,map_add,e.symm_apply_apply]
  exact hu

theorem GeoChart.graph_covers {a : E} (ha : geoUniform D e a = x)
    {U : Set (geoPlane D.toKummerPresentation e S x)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 a, z ∈ geoPeriodicLift D e S → z ∈ C.graph D e a '' U := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  let p := fun z => e.symm (z-a)
  have hp : Tendsto p (𝓝 a) (𝓝 0) := by
    have hl : Continuous p := e.symm.toContinuousLinearEquiv.continuous.comp
      (continuous_id.sub continuous_const)
    simpa only [p,sub_self,map_zero] using (hl.continuousAt (x := a)).tendsto
  let q := fun z => x + geoExp D (p z)
  have hq : Tendsto q (𝓝 a) (𝓝 x) := by
    have h0 := ((geoExp_continuous D).continuousAt (x := 0)).tendsto.comp hp
    rw [map_zero] at h0
    have h := (tendsto_const_nhds (x := x)).add h0
    rw [add_zero] at h
    exact h
  let W := geoPlaneVector D.toKummerPresentation e C.point
  have ht := C.vector_continuous.tendsto.comp hq
  rw [C.vector_center] at ht
  have hm := (W.continuous_of_finiteDimensional.continuousAt (x := 0)).tendsto.comp ht
  rw [map_zero] at hm
  filter_upwards [hm hU,hp.eventually (C.inLie_vector D)] with z hz hz'
  intro he
  have heq : q z = geoUniform D e z := by
    change x + geoUniform D e (z-a) = _
    rw [map_sub,ha,add_sub_cancel]
  have hmem : q z ∈ S := heq.symm ▸ he
  refine ⟨W (C.vectorMap (q z)),hz,?_⟩
  rw [GeoChart.graph,geoPlaneCoord_vector D.toKummerPresentation e C.point]
  change a + e (C.inLie D (C.vectorMap (x + geoExp D (p z)))) = z
  rw [hz' hmem]
  unfold p
  rw [e.apply_symm_apply,add_sub_cancel]

end
end Bogomolov
