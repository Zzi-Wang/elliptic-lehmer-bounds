import Bogomolov.MetricTransportMeasure

/-! A changed polarization is conformal on each regular complex
tangent line. The Hausdorff density is its squared length ratio. -/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z]

theorem metricAreaScale_disc (L : E ≃L[ℝ] Z) {V : Submodule ℝ E} (B : ℂ →ₗᵢ[ℝ] E)
    (hB : LinearMap.range B.toLinearMap = V) :
    metricAreaScale L V = geoJacobian (L.toContinuousLinearMap.comp B.toContinuousLinearMap) := by
  let b := Complex.orthonormalBasisOneI
  have ho := b.orthonormal.comp_linearIsometry B
  have hs : Submodule.span ℝ (range (B ∘ b)) = LinearMap.range B.toLinearMap := by
    rw [LinearMap.range_eq_map,← b.toBasis.span_eq,Submodule.map_span,
      OrthonormalBasis.coe_toBasis,← Set.range_comp]
    rfl
  have h := geoJacobian_comp_isometry (ContinuousLinearMap.id ℝ ℂ) B
  change geoJacobian B.toContinuousLinearMap = |LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)| at h
  rw [LinearMap.det_id,abs_one] at h
  rw [metricPlaneFactor_composition B.injective L.injective ho hs,h,one_mul,
    metricPlaneFactor_span _ ho (hs.trans hB)]
  rfl

theorem metricAreaScale_conformal (L : E ≃L[ℝ] Z) {V : Submodule ℝ E} (B : ℂ →ₗᵢ[ℝ] E)
    (hB : LinearMap.range B.toLinearMap = V) (C : ℂ →ₗᵢ[ℝ] Z) {r : ℝ}
    (h : ∀ z, L (B z) = r • C z) : metricAreaScale L V = r^2 := by
  have h' : L.toContinuousLinearMap.comp B.toContinuousLinearMap =
      C.toContinuousLinearMap.comp (r • ContinuousLinearMap.id ℝ ℂ) := by
    apply ContinuousLinearMap.ext
    intro z
    change L (B z) = C (r • z)
    rw [h,map_smul]
  rw [metricAreaScale_disc L B hB,h',geoJacobian_comp_isometry,
    ContinuousLinearMap.toLinearMap_smul,LinearMap.det_smul,Complex.finrank_real_complex]
  change |r^2 * LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)| = _
  rw [LinearMap.det_id,mul_one,abs_of_nonneg (sq_nonneg _)]

variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] {P : A → I → ℂ} {H : PolarizedModel P}
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (D : MetricPresentation H J Z)
    {S : Set A} {g : ℂ → geoLie H.toKummerPresentation} {B : ℂ →ₗᵢ[ℝ] E} {x : E}
    (hx : g 0 = e.symm x) (hg : AnalyticAt ℂ g 0)
    (hB : HasStrictFDerivAt (e ∘ g) B.toContinuousLinearMap 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), e (g z) ∈ geoPeriodicLift H e S)

include hg hB in
omit [FiniteDimensional ℝ Z] in
theorem MetricPresentation.scaled_disc :
    ∃ C : ℂ →ₗᵢ[ℝ] Z, ∀ z, D.change e (B z) = ‖D.change e (B 1)‖ • C z := by
  let L := D.change e
  let r := ‖L (B 1)‖
  have hr : 0 < r := norm_pos_iff.mpr (L.map_ne_zero_iff.mpr (norm_pos_iff.mp (by rw [B.norm_map,norm_one]; exact one_pos)))
  let v := D.linear (fderiv ℂ g 0 1)
  have hv (z : ℂ) : L (B z) = D.axes (z • v) := by
    rw [← metricDisk_tangent H e hg hB z,D.change_apply,e.symm_apply_apply]
    unfold v
    rw [← map_smul,← map_smul,smul_eq_mul,mul_one]
  have hn : ‖D.axes (r⁻¹ • v)‖ = 1 := by
    have hr' : ‖D.axes v‖ = r := by unfold r; rw [hv,one_smul]
    rw [map_smul,norm_smul,hr',Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  let C : ℂ →ₗᵢ[ℝ] Z := {
    (r⁻¹ • L.toLinearEquiv.toLinearMap.comp B.toLinearMap) with
    norm_map' := fun z => by
      change ‖r⁻¹ • L (B z)‖ = ‖z‖
      rw [hv,← map_smul,smul_comm]
      exact metric_hermitian_line D.model D.axes D.hermitian hn z }
  refine ⟨C,fun z => ?_⟩
  exact (smul_inv_smul₀ hr.ne' (L (B z))).symm

include hx hg hB hm in
theorem MetricPresentation.dilation_disc (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular P S) :
    D.dilation e S x = ‖D.change e (B 1)‖^2 := by
  obtain ⟨C,hc⟩ := D.scaled_disc e hg hB
  exact metricAreaScale_conformal _ B (metricDisk_plane H e hx hB hm hs hd hr) C hc


include hx hB hm in
theorem MetricPresentation.image_disc (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular D.coords S) (C : ℂ →ₗᵢ[ℝ] Z)
    {r : ℝ} (hr' : r ≠ 0) (h : ∀ z, D.change e (B z) = r • C z) :
    LinearMap.range C.toLinearMap = geoLiftPlane D.model D.axes S (D.change e x) := by
  let L := D.change e
  let p := L ∘ (e ∘ g)
  have h₀ : p 0 = L x := by unfold p; rw [Function.comp_apply,Function.comp_apply,hx,e.apply_symm_apply]
  have hp : HasFDerivAt p (L.toContinuousLinearMap.comp B.toContinuousLinearMap) 0 :=
    L.toContinuousLinearMap.hasFDerivAt.comp 0 hB.hasFDerivAt
  have h₁ : ∀ᶠ z in 𝓝 (0:ℂ), p z ∈ geoPeriodicLift D.model D.axes S := by
    filter_upwards [hm] with z hz
    change geoUniform D.model D.axes (D.change e (e (g z))) ∈ S
    rw [D.uniform]
    exact hz
  have h₂ : Function.Injective (fderiv ℝ p 0) := by
    rw [hp.fderiv]
    exact L.injective.comp B.injective
  have h₃ : geoUniform D.model D.axes (p 0) ∈ geoRegular D.coords S := by
    rw [h₀,D.uniform]; exact hr
  have h₄ := geoLift_range D.model D.axes (D.proper hs) h₃ hp.differentiableAt h₁
    (by rw [D.dimension_eq hs.integral,hd,Complex.finrank_real_complex,mul_one]) h₂
  have h₅ : (L.toContinuousLinearMap.comp B.toContinuousLinearMap).toLinearMap =
      r • C.toLinearMap := LinearMap.ext h
  rw [h₀,hp.fderiv,h₅,LinearMap.range_smul _ _ hr'] at h₄
  exact h₄

end
end Bogomolov
