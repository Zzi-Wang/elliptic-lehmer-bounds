import Bogomolov.GeoTanPLTaylor

/-! Smooth truncations of the logarithmic potential. Sublinear
growth of their mass on compact sets follows by dominated
convergence before any integrability of the logarithm is known. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
noncomputable section
variable {E : Type*} {g : E → ℝ} {x : E} {B C t : ℝ}

def geoLogNorm (g : E → ℝ) (x : E) := (-1/2:ℝ) * Real.log (g x)

def geoSmoothing (g : E → ℝ) (t : ℝ) (x : E) :=
  (-1/2:ℝ) * Real.log (g x + Real.exp (-t))

theorem geoSmoothing_tendsto (hx : 0 < g x) :
    Tendsto (fun t => geoSmoothing g t x) atTop (𝓝 (geoLogNorm g x)) := by
  have h : Tendsto (fun t : ℝ => g x + Real.exp (-t)) atTop (𝓝 (g x)) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_add (g x)
  exact (h.log hx.ne').const_mul _

theorem geoSmoothing_bounds (h₀ : 0 ≤ g x) (hB : g x ≤ B) (ht : 0 ≤ t) :
    0 ≤ Real.log (B+1)/2 + geoSmoothing g t x ∧ geoSmoothing g t x ≤ t/2 := by
  have h := Real.log_le_log (Real.exp_pos (-t))
    (le_add_of_nonneg_left h₀)
  rw [Real.log_exp] at h
  have h' := Real.log_le_log (by positivity : 0 < g x + Real.exp (-t))
    (add_le_add hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
  unfold geoSmoothing
  constructor <;> linarith

theorem geoSmoothing_pole (h₀ : 0 ≤ g x) (hC : 0 ≤ C)
    {a : ℝ} (h : g x ≤ C*a) (ht : Real.exp t * a ≤ 1) :
    t/2 - Real.log (C+1)/2 ≤ geoSmoothing g t x := by
  have h₁ : a ≤ Real.exp (-t) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact ht
  have h₂ := Real.log_le_log (by positivity : 0 < g x + Real.exp (-t))
    (show g x + Real.exp (-t) ≤ (C+1)*Real.exp (-t) by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h₂
  unfold geoSmoothing
  linarith

theorem geoSmoothing_le (hx : 0 < g x) (t : ℝ) :
    geoSmoothing g t x ≤ geoLogNorm g x :=
  mul_le_mul_of_nonpos_left (Real.log_le_log hx (le_add_of_nonneg_right (Real.exp_pos _).le))
    (by norm_num)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem geoSmoothing_smooth (hg : ContDiff ℝ 2 g) (h₀ : ∀ x, 0 ≤ g x) (t : ℝ) :
    ContDiff ℝ 2 (geoSmoothing g t) :=
  contDiff_const.mul ((hg.add contDiff_const).log fun x =>
    (add_pos_of_nonneg_of_pos (h₀ x) (Real.exp_pos _)).ne')

theorem geoSmoothing_sublinear [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ]
    (hg : ContDiff ℝ 2 g) (h₀ : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B)
    (hp : ∀ᵐ x ∂σ, 0 < g x) (L : Set E) (hL : IsCompact L) :
    Tendsto (fun t => (∫ x in L, Real.log (B+1)/2 + geoSmoothing g t x ∂σ)/t) atTop (𝓝 0) := by
  have _ : IsFiniteMeasure (σ.restrict L) := ⟨by simpa using hL.measure_lt_top (μ := σ)⟩
  let C := Real.log (B+1)/2
  let f := fun t x => (C + geoSmoothing g t x)/t
  have hm (t) : Continuous (f t) :=
    (continuous_const.add (geoSmoothing_smooth hg h₀ t).continuous).div_const _
  have hc : 0 ≤ C := div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_left ((h₀ 0).trans (hB 0)))) (by norm_num)
  have h : Tendsto (fun t => ∫ x in L, f t x ∂σ) atTop (𝓝 (∫ _ in L, (0:ℝ) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C+1)
      (Eventually.of_forall fun t => (hm _).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      have ht₀ := zero_lt_one.trans_le ht
      refine ae_of_all _ fun y => ?_
      obtain ⟨h₁,h₂⟩ := geoSmoothing_bounds (h₀ y) (hB y) ht₀.le
      change 0 ≤ C + geoSmoothing g t y at h₁
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h₁ ht₀.le),div_le_iff₀ ht₀]
      nlinarith
    · exact (ae_restrict_of_ae hp).mono fun x hx =>
        ((geoSmoothing_tendsto hx).const_add C).div_atTop tendsto_id
  simpa only [f,C,integral_div,integral_zero] using h

end
end Bogomolov