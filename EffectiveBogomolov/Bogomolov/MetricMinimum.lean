import Bogomolov.MetricLeviSection
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax

/-! Local minimum principle for a function of constant nonpositive
Laplacian. Subtracting a suitable squared norm reduces it to the
harmonic case. -/

open Filter Topology InnerProductSpace Metric
open scoped Laplacian ContDiff RealInnerProductSpace
namespace Bogomolov
noncomputable section

theorem metric_harmonic_minimum {f : ℂ → ℝ} (hf : HarmonicAt f 0)
    (hm : IsLocalMin f 0) : ∀ᶠ z in 𝓝 0, f z = f 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hf.eventually
  have ha : HarmonicOnNhd f (ball 0 r) := fun _ hz => h hz
  obtain ⟨g,hg,he⟩ := ha.exists_analyticOnNhd_ball_re_eq
  have hb := ball_mem_nhds (0:ℂ) hr
  have h₀ : (g 0).re = f 0 := he (mem_ball_self hr)
  have hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (Complex.exp ∘ g) z := by
    filter_upwards [hb] with z hz
    exact (hg z hz).cexp.differentiableAt
  have hx : IsLocalMin (norm ∘ (Complex.exp ∘ g)) 0 := by
    filter_upwards [hb,hm] with z hz hz'
    simp only [Function.comp_apply,Complex.norm_exp,h₀,Real.exp_le_exp]
    exact le_trans (show f 0 ≤ f z from hz') (he hz).ge
  have hc := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hd hx).resolve_right
    (Complex.exp_ne_zero _)
  filter_upwards [hc,hb] with z hz hz'
  have he' := congrArg norm hz
  simp only [Function.comp_apply,Complex.norm_exp,Real.exp_injective.eq_iff,h₀] at he'
  exact (he hz').symm.trans he'

theorem metric_laplacian_norm_sq (z : ℂ) : Δ (fun t : ℂ => ‖t‖^2) z = 4 := by
  let A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (2:ℝ) • innerSL ℝ
  have hd : fderiv ℝ (fun t : ℂ => ‖t‖^2) = A := by
    rw [fderiv_norm_sq]
    ext x y
    change (2:ℕ) • ⟪x,y⟫ = (2:ℝ) * ⟪x,y⟫
    rw [two_smul,two_mul]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,hd,
    ContinuousLinearMap.fderiv]
  change 2 * ⟪(1:ℂ),(1:ℂ)⟫ + 2 * ⟪Complex.I,Complex.I⟫ = 4
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Complex.norm_I,norm_one]
  norm_num

theorem metric_minimum_rigidity {f : ℂ → ℝ} {C : ℝ}
    (hd : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 f z ∧ Δ f z = C)
    (hm : IsLocalMin f 0) (hc : C ≤ 0) :
    ∀ᶠ z in 𝓝 0, f z = f 0 := by
  let p := fun t : ℂ => ‖t‖^2
  let g := f - (C/4) • p
  have hp : ContDiff ℝ 2 p := contDiff_norm_sq ℝ
  have hv : ContDiff ℝ 2 ((C/4) • p) := contDiff_const.smul hp
  have hh : HarmonicAt g 0 := by
    refine ⟨hd.self_of_nhds.1.sub hv.contDiffAt,?_⟩
    filter_upwards [hd] with z hz
    change Δ (f - (C/4) • p) z = 0
    rw [hz.1.laplacian_sub hv.contDiffAt,hz.2,laplacian_smul _ hp.contDiffAt,smul_eq_mul]
    unfold p
    rw [metric_laplacian_norm_sq]
    ring
  have h₀ : g 0 = f 0 := by simp [g,p]
  have he (z : ℂ) : f z ≤ g z := by
    change f z ≤ f z - (C/4)*‖z‖^2
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hc (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg ‖z‖)
    linarith
  have hx : IsLocalMin g 0 := by
    filter_upwards [hm] with z hz
    exact h₀.trans_le ((show f 0 ≤ f z from hz).trans (he z))
  filter_upwards [hm,metric_harmonic_minimum hh hx] with z hz hz'
  exact le_antisymm ((he z).trans_eq (hz'.trans h₀)) hz

end
end Bogomolov
