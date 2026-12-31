import Bogomolov.GeoTanTangential

/-! A local inverse to the lifted parametrization establishes that
the analytic tangent space is the prescribed algebraic tangent plane,
including at parameters different from the centre of a chart. -/
namespace Bogomolov
open Set Filter Topology Module
noncomputable section
variable {I A E W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}
    {x : A} (C : GeoChart D.toKummerPresentation S x)

def GeoChart.inverseGraph (z : E) :=
  geoPlaneVector D.toKummerPresentation e C.point (C.vectorMap (geoUniform D e z))

omit [FiniteDimensional ℝ E] in
theorem GeoChart.inverseGraph_zero {a : E} (ha : geoUniform D e a = x) :
    C.inverseGraph D e a = 0 := by
  rw [GeoChart.inverseGraph,ha,C.vector_center,map_zero]

theorem GeoChart.inverseGraph_analytic {a : E} (ha : geoUniform D e a = x) :
    AnalyticAt ℝ (C.inverseGraph D e) a := by
  let V := geoPlaneVector D.toKummerPresentation e C.point
  have h := C.vector_holomorphic (geoExp_holomorphic D (e.symm a))
    (show P (geoExp D (e.symm a)) (D.entry x) ≠ 0 from
      (show P (geoUniform D e a) (D.entry x) ≠ 0 by rw [ha]; exact D.entry_ne _))
  have h' : AnalyticAt ℝ (C.vectorMap ∘ geoUniform D e) a :=
    h.restrictScalars.comp (e.symm.toContinuousLinearEquiv.analyticAt a)
  exact (V.toContinuousLinearMap.analyticAt _).comp h'

theorem GeoChart.graph_inverse {a : E} (ha : geoUniform D e a = x) :
    ∀ᶠ z in 𝓝 a, z ∈ geoPeriodicLift D e S →
      C.graph D e a (C.inverseGraph D e z) = z := by
  let p := fun z => e.symm (z-a)
  have hp : Tendsto p (𝓝 a) (𝓝 0) := by
    have hl : Continuous p := e.symm.toContinuousLinearEquiv.continuous.comp
      (continuous_id.sub continuous_const)
    simpa only [p,sub_self,map_zero] using (hl.continuousAt (x := a)).tendsto
  filter_upwards [hp.eventually (C.inLie_vector D)] with z hz
  intro h
  have he : x + geoExp D (p z) = geoUniform D e z := by
    change x + geoUniform D e (z-a) = _
    rw [map_sub,ha,add_sub_cancel]
  rw [GeoChart.graph,GeoChart.inverseGraph,geoPlaneCoord_vector,← he,hz (by rw [he]; exact h)]
  unfold p
  rw [e.apply_symm_apply,add_sub_cancel]

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {φ : W → E} {u : W}

omit [FiniteDimensional ℝ W] in
theorem geoLift_range_le (hs : IntegralProper P S)
    (hx : geoUniform D e (φ u) ∈ geoRegular P S) (hf : DifferentiableAt ℝ φ u)
    (hm : ∀ᶠ v in 𝓝 u, φ v ∈ geoPeriodicLift D e S) :
    LinearMap.range (fderiv ℝ φ u).toLinearMap ≤ geoLiftPlane D e S (φ u) := by
  let C := geoRegularChart D hs hx
  let F := C.graph D e (φ u)
  let G := C.inverseGraph D e
  have hG : G (φ u) = 0 := C.inverseGraph_zero D e rfl
  have he : φ =ᶠ[𝓝 u] F ∘ G ∘ φ := by
    filter_upwards [hm,hf.continuousAt.tendsto.eventually (C.graph_inverse D e rfl)] with y hy ha
    exact (ha hy).symm
  let V := geoPlane D.toKummerPresentation e S (geoUniform D e (φ u))
  have hF : HasFDerivAt F V.subtypeL ((G ∘ φ) u) := by
    rw [Function.comp_apply,hG]
    exact (C.graph_derivative D e _).hasFDerivAt
  have h' := (hF.comp u (((C.inverseGraph_analytic D e rfl).differentiableAt.comp u
    hf).hasFDerivAt)).congr_of_eventuallyEq he
  rw [h'.fderiv]
  rintro _ ⟨v,rfl⟩
  exact (fderiv ℝ (G ∘ φ) u v).prop

omit [FiniteDimensional ℝ W] in
theorem geoLift_range (hs : IntegralProper P S)
    (hx : geoUniform D e (φ u) ∈ geoRegular P S) (hf : DifferentiableAt ℝ φ u)
    (hm : ∀ᶠ v in 𝓝 u, φ v ∈ geoPeriodicLift D e S)
    (hd : finrank ℝ W = 2 * dimension P S) (hi : Function.Injective (fderiv ℝ φ u)) :
    LinearMap.range (fderiv ℝ φ u).toLinearMap = geoLiftPlane D e S (φ u) := by
  apply Submodule.eq_of_le_of_finrank_eq (geoLift_range_le D e hs hx hf hm)
  exact (LinearMap.finrank_range_of_inj hi).trans (hd.trans (geoPlane_rank _ e hx).symm)

end
end Bogomolov