import Bogomolov.MetricDiskBound
import Bogomolov.MetricPowerLevi
import Bogomolov.GeoTanSectionSmooth

/-! The second derivative on a holomorphic disc. Opposite contributions
from the acceleration in the two real directions cancel. -/

open Set Filter Topology Module
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem metricHessian_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : V → E} {f : E → X} {z : V} (hg : ContDiffAt ℝ 2 g z)
    (hf : ContDiffAt ℝ 2 f (g z)) (u v : V) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z u v =
      fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z u v) +
      fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z u) (fderiv ℝ g z v) := by
  have hc := (hg.differentiableAt (by simp)).continuousAt.tendsto
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z] fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp),hc.eventually (hf.eventually (by simp))]
      with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have h₁ := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h := (h₁.comp z (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp h₂
  rw [(h.congr_of_eventuallyEq he).fderiv]
  rfl

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    {g : ℂ → V} {z : ℂ}

theorem metricHessian_holomorphic (hg : AnalyticAt ℂ g z) :
    fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I =
      -fderiv ℝ (fderiv ℝ g) z 1 1 := by
  let J := (Complex.I • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ
  let K := (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have hi (v) : K (K v) = -v := by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have h : ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ g y (J v) = K (fderiv ℝ g y v) := by
    filter_upwards [hg.eventually_analyticAt] with y hy
    intro v
    rw [(hy.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact (fderiv ℂ g y).map_smul Complex.I v
  have hJ : J 1 = Complex.I := mul_one _
  simpa only [hJ] using geo_complex_hessian hg.restrictScalars J K hi h 1 1

theorem metricLevi_disc {f : V → ℝ}
    (hg : AnalyticAt ℂ g z) (hf : ContDiffAt ℝ 2 f (g z)) :
    leviPair (f ∘ g) z 1 1 =
      leviPair f (g z) (fderiv ℂ g z 1) (fderiv ℂ g z 1) := by
  have h : ContDiffAt ℝ 2 g z := hg.restrictScalars.contDiffAt
  rw [leviPair,leviPair,smul_eq_mul,mul_one,metricHessian_comp h hf,
    metricHessian_comp h hf,metricHessian_holomorphic hg,map_neg,
    (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  have he : (fderiv ℂ g z) Complex.I = Complex.I • (fderiv ℂ g z) 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  have hi (x) : (fderiv ℂ g z).restrictScalars ℝ x = (fderiv ℂ g z) x := rfl
  simp only [hi,he]
  ring

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V] in
theorem metricHessian_linear (L : V →L[ℝ] E) {f : E → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f (L x)) (u v : V) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x u v = fderiv ℝ (fderiv ℝ f) (L x) (L u) (L v) := by
  have hz : fderiv ℝ (fderiv ℝ L) x = 0 := by
    rw [show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
    simp
  rw [metricHessian_comp L.contDiff.contDiffAt hf,hz,L.fderiv]
  simp

end
end Bogomolov
