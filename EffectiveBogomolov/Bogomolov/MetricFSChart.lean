import Bogomolov.MetricSystemVolume
import Bogomolov.FSGram

/-! Normalization of Fubini--Study curvature on [1:z]. The Hermitian
Levi form of log√(1+‖z‖²) is exactly the Gaussian incidence density
fsPair. In particular it carries the factor 1/π in every complex
direction. -/

open Filter Topology InnerProductSpace
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff
namespace Bogomolov
noncomputable section

variable {J E : Type*} [Fintype J]

def fsChartPoint (z : J → ℂ) : EuclideanSpace ℂ (Option J) :=
  WithLp.toLp 2 (fun i => i.elim 1 z)

def fsChartLinear : (J → ℂ) →L[ℂ] EuclideanSpace ℂ (Option J) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => i.elim 0 z)
      map_add' := by
        intro x y
        ext i
        cases i <;> simp
      map_smul' := by
        intro a x
        ext i
        cases i <;> simp }

theorem fsChartPoint_eq (z : J → ℂ) :
    fsChartPoint z = fsChartPoint (0 : J → ℂ) + fsChartLinear z := by
  ext i
  cases i <;> simp [fsChartPoint,fsChartLinear]

omit [Fintype J] in
theorem fsChartPoint_ne (z : J → ℂ) : fsChartPoint z ≠ 0 := by
  intro h
  have e : (1:ℂ) = 0 := congrArg (fun t : EuclideanSpace ℂ (Option J) => t none) h
  exact one_ne_zero e

theorem fsChartPoint_norm (z : J → ℂ) : ‖fsChartPoint z‖ = chartRadius z := by
  rw [EuclideanSpace.norm_eq,Fintype.sum_option]
  simp [fsChartPoint,chartRadius]

theorem fsChartPoint_self (z : J → ℂ) :
    ⟪fsChartPoint z,fsChartPoint z⟫_ℂ = (chartRadius z:ℂ)^2 := by
  rw [inner_self_eq_norm_sq_to_K,fsChartPoint_norm]
  rfl

theorem fsChartPoint_linear (z u : J → ℂ) :
    ⟪fsChartPoint z,fsChartLinear u⟫_ℂ = hermPair z u := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [fsChartPoint,fsChartLinear,hermPair,RCLike.inner_apply,mul_comm]

theorem fsChartLinear_pair (u v : J → ℂ) :
    ⟪fsChartLinear u,fsChartLinear v⟫_ℂ = hermPair u v := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [fsChartLinear,hermPair,RCLike.inner_apply,mul_comm]

theorem fsPair_chart (z u v : J → ℂ) :
    fsHermitian (fsChartPoint z) (fsChartLinear u) (fsChartLinear v) = fsPair z u v := by
  rw [fsHermitian,fsChartPoint_self,fsChartLinear_pair,fsChartPoint_linear,
    ← inner_conj_symm (fsChartLinear u) (fsChartPoint z),fsChartPoint_linear,hermPair_star,fsPair]
  have h := (radius_complex z).1
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] {p : E → J → ℂ} {x : E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem fsChartPoint_analytic (hp : AnalyticAt ℂ p x) : AnalyticAt ℂ (fsChartPoint ∘ p) x := by
  simp only [Function.comp_def,fsChartPoint_eq (p _)]
  exact analyticAt_const.fun_add (((fsChartLinear (J := J)).analyticAt (p x)).fun_comp hp)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem fsChartPoint_deriv (hp : AnalyticAt ℂ p x) (u : E) :
    fderiv ℂ (fsChartPoint ∘ p) x u = fsChartLinear (fderiv ℂ p x u) := by
  have he : fsChartPoint ∘ p = fun z => fsChartPoint (0 : J → ℂ) + (fsChartLinear ∘ p) z :=
    funext fun z => fsChartPoint_eq _
  rw [he,((fsChartLinear.hasFDerivAt.comp x hp.differentiableAt.hasFDerivAt).const_add _).fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem fsChart_log_smooth (hp : AnalyticAt ℂ p x) :
    ContDiffAt ℝ ∞ (fun z => Real.log (chartRadius (p z))) x := by
  simpa only [Function.comp_apply,fsChartPoint_norm] using
    fs_potential_smooth (fsChartPoint_analytic hp) (fsChartPoint_ne _)

theorem fsChart_log_levi (hp : AnalyticAt ℂ p x) (u v : E) :
    hermitianLevi (fun z => Real.log (chartRadius (p z))) x u v =
      fsPair (p x) (fderiv ℂ p x u) (fderiv ℂ p x v) := by
  have h := metric_levi_fs (fsChartPoint_analytic hp) (fsChartPoint_ne _) u v
  rw [fsChartPoint_deriv hp,fsChartPoint_deriv hp] at h
  simpa only [Function.comp_apply,fsChartPoint_norm,fsPair_chart] using h

end
end Bogomolov
