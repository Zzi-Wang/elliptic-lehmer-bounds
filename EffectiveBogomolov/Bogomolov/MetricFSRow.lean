import Bogomolov.MetricLeviVolume

/-! Differential identities for the Fubini--Study potential. A
holomorphic lift into a complex inner product space is allowed, so the
formulas also apply to projective maps with redundant coordinates. -/

open Filter Topology InnerProductSpace
open scoped ComplexInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {x : E}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {p q : E → F}

theorem metric_inner_derivative (hp : DifferentiableAt ℂ p x)
    (hq : DifferentiableAt ℂ q x) (v : E) :
    fderiv ℝ (fun y => ⟪p y,q y⟫_ℂ) x v =
      ⟪p x,fderiv ℂ q x v⟫_ℂ + ⟪fderiv ℂ p x v,q x⟫_ℂ := by
  have h := (hp.hasFDerivAt.restrictScalars ℝ).inner ℂ (hq.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  rfl

theorem metric_inner_partial (hp : DifferentiableAt ℂ p x) (hq : DifferentiableAt ℂ q x) (v : E) :
    metricPartial v (Complex.I • v) (fun y => ⟪p y,q y⟫_ℂ) x =
      2 * ⟪p x,fderiv ℂ q x v⟫_ℂ := by
  rw [metricPartial,metric_inner_derivative hp hq,metric_inner_derivative hp hq,
    map_smul,map_smul,inner_smul_right,inner_smul_left,Complex.conj_I]
  linear_combination (⟪fderiv ℂ p x v,q x⟫_ℂ - ⟪p x,fderiv ℂ q x v⟫_ℂ) * Complex.I_sq

theorem metric_norm_log_derivative (hp : DifferentiableAt ℂ p x)
    (hn : p x ≠ 0) (v : E) :
    fderiv ℝ (fun y => Real.log ‖p y‖) x v =
      (⟪p x,fderiv ℂ p x v⟫_ℂ).re / ‖p x‖^2 := by
  have h := (((hp.hasFDerivAt.restrictScalars ℝ).norm_sq).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).const_mul (1/2)
  have he (y : E) : (1/2:ℝ) * Real.log (‖p y‖^2) = Real.log ‖p y‖ := by
    rw [Real.log_pow]; norm_num; ring
  simp_rw [he] at h
  rw [h.fderiv]
  change (1/2:ℝ) * ((‖p x‖^2)⁻¹ * ((2:ℕ) • inner ℝ (p x) (fderiv ℂ p x v))) = _
  rw [real_inner_eq_re_inner ℂ,RCLike.re_to_complex,two_smul]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem metricPartial_leibniz {f g : E → ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a b : E) :
    metricPartial a b (fun y => f y * g y) x =
    metricPartial a b f x * g x + f x * metricPartial a b g x := by
  unfold metricPartial
  rw [fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x a + g x * fderiv ℝ f x a -
    Complex.I * (f x * fderiv ℝ g x b + g x * fderiv ℝ f x b) = _
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem metricPartial_congr {f g : E → ℂ} (he : f =ᶠ[𝓝 x] g) (a b : E) :
    metricPartial a b f x = metricPartial a b g x := by
  rw [metricPartial,metricPartial,he.fderiv_eq]

variable [FiniteDimensional ℝ E]

theorem metric_norm_log_row (hp : DifferentiableAt ℂ p x) (hn : p x ≠ 0) (u : E) :
    leviRow (fun y => Real.log ‖p y‖) u x =
      ⟪fderiv ℂ p x u,p x⟫_ℂ / ((‖p x‖^2 * (2*Real.pi) : ℝ) : ℂ) := by
  unfold leviRow
  change Complex.mk (fderiv ℝ (fun y => Real.log ‖p y‖) x u / (2*Real.pi))
    (fderiv ℝ (fun y => Real.log ‖p y‖) x (Complex.I • u) / (2*Real.pi)) = _
  rw [metric_norm_log_derivative hp hn,metric_norm_log_derivative hp hn,map_smul,
    inner_smul_right,Complex.I_mul_re,← inner_conj_symm (fderiv ℂ p x u) (p x)]
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem metric_norm_log_clear (hp : DifferentiableAt ℂ p x) (hn : p x ≠ 0) (u : E) :
    ((2*Real.pi:ℝ):ℂ) * (leviRow (fun y => Real.log ‖p y‖) u x * ⟪p x,p x⟫_ℂ) =
      ⟪fderiv ℂ p x u,p x⟫_ℂ := by
  rw [metric_norm_log_row hp hn,inner_self_eq_norm_sq_to_K]
  have hp' : (‖p x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  have hπ : ((2*Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_mul (‖p x‖^2),Complex.ofReal_pow]
  field_simp
  rfl

end
end Bogomolov
