import Bogomolov.MetricCurveVolume

/-! A one-sided local upper bound and convergence of the total masses
give strong convergence of the densities; the positive error is
handled by dominated convergence. -/

open Set Filter Topology MeasureTheory
namespace Bogomolov
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → X → ℝ} {b : X → ℝ}

theorem metricDensity_limit [IsFiniteMeasure μ] (ha : ∀ n, Integrable (a n) μ)
    (hb : Integrable b μ) (hp : ∀ᵐ x ∂μ, 0 ≤ b x)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ, a n x ≤ C)
    (hu : ∀ᵐ x ∂μ, ∀ r > b x, ∀ᶠ n : ℕ in atTop, a n x ≤ r)
    (hm : Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, b x ∂μ))) :
    Tendsto (fun n => ∫ x, |a n x - b x| ∂μ) atTop (𝓝 0) := by
  let g := fun n x => |a n x - b x| + (a n x - b x)
  have hg (n) : Integrable (g n) μ := ((ha n).sub hb).abs.add ((ha n).sub hb)
  have hi : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ, ‖g n x‖ ≤ 2*C := by
    filter_upwards [hc] with n hn
    filter_upwards [hn,hp] with x hx hx'
    rw [Real.norm_eq_abs,abs_le]
    unfold g
    rcases le_total (a n x) (b x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor <;> linarith
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [hu] with x hx
    rw [tendsto_order]
    refine ⟨fun r hr => Eventually.of_forall (fun n => ?_),fun r hr => ?_⟩
    · unfold g
      linarith [neg_le_abs (a n x - b x)]
    · filter_upwards [hx (b x + r/3) (by linarith)] with n hn
      unfold g
      rcases le_total (a n x) (b x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := g)
    (f := fun _ => 0) (fun _ => 2*C)
    (Eventually.of_forall fun n => (hg n).aestronglyMeasurable) hi (integrable_const _) hl
  have hs := ht.sub (hm.sub_const (∫ x, b x ∂μ))
  rw [integral_zero,sub_self,sub_self] at hs
  apply hs.congr'
  refine Eventually.of_forall fun n => ?_
  unfold g
  have hh : Integrable (fun x => a n x - b x) μ := (ha n).sub hb
  dsimp only
  rw [integral_add hh.abs hh,integral_sub (ha n) hb,add_sub_cancel_right]

theorem metricDensity_test (ha : ∀ n, Integrable (a n) μ) (hb : Integrable b μ)
    (h : Tendsto (fun n => ∫ x, |a n x - b x| ∂μ) atTop (𝓝 0))
    {F : X → ℝ} {K : ℝ} (hf : AEStronglyMeasurable F μ) (hk : ∀ᵐ x ∂μ, ‖F x‖ ≤ K) :
    Tendsto (fun n => ∫ x, F x * a n x ∂μ) atTop (𝓝 (∫ x, F x * b x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := h.const_mul K
  rw [mul_zero] at hl
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [← integral_sub ((ha n).bdd_mul hf hk) (hb.bdd_mul hf hk),← integral_const_mul]
  apply norm_integral_le_of_norm_le (((ha n).sub hb).abs.const_mul K)
  filter_upwards [hk] with x hx
  simp only [Pi.sub_apply,← mul_sub,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hx) (abs_nonneg _)

end
end Bogomolov
