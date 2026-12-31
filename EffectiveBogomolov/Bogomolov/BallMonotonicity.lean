import Bogomolov.Stationary
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! Monotonicity at every radius, with extension from regular centres to
their closure. -/
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ} {c r R a : ℝ}

private theorem radial_lower (d : ℕ) (z : E) (hr : 0 < r) (ha : r < a) :
    σ.real (ball z r) / a^(2*d) ≤
      ∫ y, radial d z (r^2/a^2) (1/a^2) y ∂σ := by
  have ha' := hr.trans ha
  have hc : r^2/a^2 < 1 := (div_lt_one (by positivity)).mpr
    (pow_lt_pow_left₀ ha hr.le (by decide : 2 ≠ 0))
  have he : σ.real (ball z r) / a^(2*d) =
      ∫ y, (ball z r).indicator (fun _ => (1/a^2)^d) y ∂σ := by
    rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul,pow_mul,div_pow,one_pow]
    ring
  rw [he]
  apply integral_mono ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top))
    (radial_integrable d z hc (by positivity))
  intro y
  by_cases hy : y ∈ ball z r
  · have hyy : ‖y-z‖ < r := by rwa [mem_ball, dist_eq_norm] at hy
    have hle : 1/a^2*‖y-z‖^2 ≤ r^2/a^2 := by
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hyy.le _) (by positivity)
    rw [indicator_of_mem hy,radial,cutoff_one hc hle,mul_one]
  · rw [indicator_of_notMem hy,radial]
    exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

private theorem radial_upper (d : ℕ) (z : E) (hc : c < 1) (hR : 0 < R) :
    (∫ y, radial d z c (1/R^2) y ∂σ) ≤ σ.real (ball z R) / R^(2*d) := by
  have he : σ.real (ball z R) / R^(2*d) =
      ∫ y, (ball z R).indicator (fun _ => (1/R^2)^d) y ∂σ := by
    rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul,pow_mul,div_pow,one_pow]
    ring
  rw [he]
  apply integral_mono (radial_integrable d z hc (by positivity))
    ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top))
  intro y
  by_cases hy : y ∈ ball z R
  · rw [indicator_of_mem hy,radial]
    exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  · have hyy : R ≤ ‖y-z‖ := by rwa [mem_ball,dist_eq_norm,not_lt] at hy
    have hle : 1 ≤ 1/R^2*‖y-z‖^2 := by
      rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
      exact pow_le_pow_left₀ hR.le hyy _
    rw [indicator_of_notMem hy,radial,cutoff_zero hc hle,mul_zero]

variable {T : E → Fin (2*d) → E}

theorem Stationary.ball_mono (h : Stationary σ T) (z : E) (hr : 0 < r) (hlt : r < R) :
    σ.real (ball z r) / r^(2*d) ≤ σ.real (ball z R) / R^(2*d) := by
  have hR := hr.trans hlt
  have hlim : Tendsto (fun a : ℝ => σ.real (ball z r) / a^(2*d)) (𝓝[>] r)
      (𝓝 (σ.real (ball z r) / r^(2*d))) :=
    (show ContinuousAt (fun a : ℝ => σ.real (ball z r) / a^(2*d)) r from
      continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hr.ne')).continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
    with a ha ha'
  change r < a at ha
  change a < R at ha'
  have hb := hr.trans ha
  have hc : r^2/a^2 < 1 := (div_lt_one (by positivity)).mpr
    (pow_lt_pow_left₀ ha hr.le (by decide : 2 ≠ 0))
  have hs : 1/R^2 ≤ 1/a^2 := by gcongr
  exact (radial_lower d z hr ha).trans
    ((h.radial_antitone z hc (show 0 < 1/R^2 by positivity)
      (show 0 < 1/a^2 by positivity) hs).trans (radial_upper d z hc hR))

def RegularDensity (σ : Measure E) (d : ℕ) (z : E) : Prop :=
  Tendsto (fun r : ℝ => σ.real (ball z r) / r^(2*d)) (𝓝[>] 0)
    (𝓝 (Real.pi^d / d.factorial))

theorem Stationary.regular_lower (h : Stationary σ T) {z : E}
    (hz : RegularDensity σ d z) (hR : 0 < R) :
    planeBall d R ≤ σ.real (ball z R) := by
  rw [planeBall,mul_comm,← le_div_iff₀ (by positivity : 0 < R^(2*d))]
  apply le_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)]
    with a ha ha'
  exact h.ball_mono z ha ha'

theorem Stationary.ball_lower (h : Stationary σ T) {z : E}
    (hz : z ∈ closure {x | RegularDensity σ d x}) (hR : 0 < R) :
    ENNReal.ofReal (planeBall d R) ≤ σ (ball z R) := by
  apply ENNReal.ofReal_le_of_le_toReal
  have hlim : Tendsto (planeBall d) (𝓝[<] R) (𝓝 (planeBall d R)) :=
    (show Continuous (planeBall d) by unfold planeBall; fun_prop).continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)]
    with a ha ha'
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hz (R-a) (sub_pos.mpr ha)
  apply (h.regular_lower hx (show 0 < a from ha')).trans
  apply measureReal_mono _ measure_ball_ne_top
  intro y hy
  rw [mem_ball] at hy ⊢
  rw [dist_comm] at hd
  exact lt_of_le_of_lt (dist_triangle y x z) (by linarith)
end
end Bogomolov
