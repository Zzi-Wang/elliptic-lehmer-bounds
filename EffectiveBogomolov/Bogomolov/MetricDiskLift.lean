import Bogomolov.MetricDiskChart

/-! Pullback of a smooth ambient function to a unit tangent disc.
The real trace on the tangent plane is its planar Laplacian. -/

open Set Filter Topology Module Metric
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℂ → E} {L : ℂ →ₗᵢ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem metricDisk_inj (hγ : HasStrictFDerivAt γ L.toContinuousLinearMap 0) :
    ∃ U ∈ 𝓝 0, InjOn γ U := by
  have he := hγ.isLittleO.def (by norm_num : 0 < (1/2:ℝ))
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp he
  refine ⟨U ∩ V,inter_mem hU hV,fun x hx y hy hxy => ?_⟩
  have h' : ‖γ x - γ y - L (x-y)‖ ≤ (1/2:ℝ) * ‖x-y‖ := h (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩)
  rw [hxy,sub_self,zero_sub,norm_neg,L.norm_map] at h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

omit [FiniteDimensional ℝ E] in
theorem metricDisk_area (hγ : HasStrictFDerivAt γ L.toContinuousLinearMap 0) :
    areaFactor γ 0 = 1 := by
  change geoJacobian (fderiv ℝ γ 0) = 1
  rw [hγ.hasFDerivAt.fderiv]
  have h := geoJacobian_comp_isometry (ContinuousLinearMap.id ℝ ℂ) L
  change geoJacobian _ = |LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)| at h
  rw [LinearMap.det_id,abs_one] at h
  exact h

theorem metricDisk_trace {W : Submodule ℝ E} (L : ℂ →ₗᵢ[ℝ] E)
    (hW : LinearMap.range L.toLinearMap = W) (M : E →L[ℝ] E) :
    geoProjTrace W M = ⟪L 1,M (L 1)⟫ + ⟪L Complex.I,M (L Complex.I)⟫ := by
  let b := Complex.orthonormalBasisOneI
  have ho := b.orthonormal.comp_linearIsometry L
  have hs : Submodule.span ℝ (range (L ∘ b)) = W := by
    rw [← hW,LinearMap.range_eq_map,← b.toBasis.span_eq,Submodule.map_span,
      OrthonormalBasis.coe_toBasis,← Set.range_comp]
    rfl
  rw [geoProjTrace_orthonormal ho hs,Fin.sum_univ_two]
  simp only [Function.comp_apply,b,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,
    Matrix.cons_val_one]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : ℂ → geoLie H.toKummerPresentation} {x : E}
    (hx : g 0 = e.symm x) (hg : AnalyticAt ℂ g 0)
    (hL : HasStrictFDerivAt (e ∘ g) L.toContinuousLinearMap 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), e (g z) ∈ geoPeriodicLift H e S)

omit [FiniteDimensional ℝ E] [DecidableEq I] in
include hg hL in
theorem metricDisk_tangent (z : ℂ) : e (fderiv ℂ g 0 z) = L z := by
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (T.hasFDerivAt.comp 0 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
    hL.hasFDerivAt
  exact DFunLike.congr_fun h z

include hx hL hm in
theorem metricDisk_plane (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular P S) :
    LinearMap.range L.toLinearMap = geoLiftPlane H e S x := by
  have h₀ : (e ∘ g) 0 = x := by rw [Function.comp_apply,hx,e.apply_symm_apply]
  have hu : Function.Injective (fderiv ℝ (e ∘ g) 0) := by
    rw [hL.hasFDerivAt.fderiv]; exact L.injective
  have he := geoLift_range H e hs (φ := e ∘ g) (by rw [h₀]; exact hr)
    hL.hasFDerivAt.differentiableAt hm (by rw [hd,mul_one,Complex.finrank_real_complex]) hu
  rw [hL.hasFDerivAt.fderiv,h₀] at he
  exact he

include hx hg hL hm in
theorem metricDisk_test (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular P S) {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    leviPair ((F ∘ e) ∘ g) 0 1 1 = geoTangentialDiv H e S (∇ F) x / (2*Real.pi) := by
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hs' : ContDiffAt ℝ 2 (F ∘ e) (g 0) := (hF.comp T.contDiff).contDiffAt
  have h₀ : T (g 0) = x := (congrArg T hx).trans (e.apply_symm_apply _)
  have h₁ (z : ℂ) : T (fderiv ℂ g 0 z) = L z := metricDisk_tangent H e hg hL z
  have h₂ : T (Complex.I • fderiv ℂ g 0 1) = L Complex.I := by
    rw [← map_smul,smul_eq_mul,mul_one,h₁]
  have hπ := metricDisk_plane H e hx hL hm hs hd hr
  rw [metricLevi_disc hg hs',geoTangentialDiv,metricDisk_trace L hπ,geoGradient_derivative hF,
    geoGradient_derivative hF,leviPair]
  change (fderiv ℝ (fderiv ℝ (F ∘ T)) (g 0) _ _ +
    fderiv ℝ (fderiv ℝ (F ∘ T)) (g 0) _ _) / _ = _
  rw [metricHessian_linear T hF.contDiffAt,metricHessian_linear T hF.contDiffAt,h₀,h₁,h₂]

end
end Bogomolov
