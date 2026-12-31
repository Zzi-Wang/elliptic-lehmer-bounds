import Bogomolov.GeoTanCutoff

/-! Quantitative first-variation error for a cutoff. On a compact
set where the measure has growth of order n+1, each cutoff in a ball
of radius r costs at most a fixed multiple of r to the power n. -/
namespace Bogomolov
open Set Filter Topology Metric Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def geoCutCost (K : Set E) (c : ℝ) (a : E) (r : ℝ) :=
  (ball a (3*r) ∩ K).indicator (fun _ => c / r)

omit [InnerProductSpace ℝ E] in
theorem geoCutCost_integrable {K : Set E} (hK : IsCompact K)
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (c : ℝ) (a : E) (r : ℝ) :
    Integrable (geoCutCost K c a r) μ := by
  rw [geoCutCost,integrable_indicator_iff (measurableSet_ball.inter hK.measurableSet)]
  exact integrableOn_const ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne

omit [InnerProductSpace ℝ E] in
theorem geoCutCost_integral {K : Set E} (hK : IsCompact K)
    {μ : Measure E} {B : ℝ≥0∞} {n : ℕ} (hB : B < ⊤)
    (hg : ∀ z : E, ∀ r : ℝ, 0 < r → μ (ball z r ∩ K) ≤
      B * ENNReal.ofReal r ^ (n+1))
    {c : ℝ} (hc : 0 < c) (a : E) {r : ℝ} (hr : 0 < r) :
    ∫ y, geoCutCost K c a r y ∂μ ≤ B.toReal * c * 3^(n+1) * r^n := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hB.ne
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne) (hg a (3*r) (by positivity))
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at h
  rw [geoCutCost,integral_indicator_const _ (measurableSet_ball.inter hK.measurableSet),
    smul_eq_mul,measureReal_def]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ c / r)).trans_eq ?_
  rw [mul_pow,pow_succ r]
  field_simp

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geo_cut_variation (hs : IntegralProper P S)
    {V : E → E} (hv : ContDiff ℝ 1 V) (hvc : HasCompactSupport V)
    {M : ℝ} (hM : 0 ≤ M) (hv₁ : ∀ x, ‖V x‖ ≤ M) (hv₂ : ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    {B : ℝ≥0∞} {n : ℕ} (hB : B < ⊤)
    (hg : ∀ z : E, ∀ r : ℝ, 0 < r → geoCycleMeasure D e S (ball z r ∩ tsupport V) ≤
      B * ENNReal.ofReal r ^ (n+1))
    {c : ℝ} (hc : 0 < c) {a : ℕ → E} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    {s : Finset ℕ} {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    (he : ∀ y, geoCutError b y ≤
      ∑ i ∈ s, (ball (a i) (3*r i)).indicator (fun _ => c / r i) y) :
    ‖geoFirstVariation D e S (V-b • V)‖ ≤
      ((finrank ℝ E : ℝ) * M * (B.toReal * c * 3^(n+1))) * ∑ i ∈ s, (r i)^n := by
  classical
  have _ := geoCycle_finite_compacts D e hs
  let C := fun i => geoCutCost (tsupport V) c (a i) (r i)
  let μ := geoCycleMeasure D e S
  have hi (i) : Integrable (C i) μ := geoCutCost_integrable hvc.isCompact _ _ _
  let h := fun y => ((finrank ℝ E : ℝ) * M) * ∑ i ∈ s, C i y
  have hint : Integrable h μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  have hbound (y) : ‖geoTangentialDiv D e S (V-b • V) y‖ ≤ h y := by
    by_cases hy : y ∈ tsupport V
    · apply (geoTangentialDiv_bound _ _ _ _ _).trans
      have h' : geoCutError b y ≤ ∑ i ∈ s, C i y := by
        simpa only [C,geoCutCost,Set.indicator_apply,mem_inter_iff,hy,and_true] using he y
      have hd := geo_cut_field (hb.differentiable one_ne_zero y)
        (hv.differentiable one_ne_zero y) (hv₁ y) (hv₂ y)
      unfold h
      rw [mul_assoc,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right h' hM))
        (by positivity)
    · have hz : y ∉ tsupport (V - b • V) :=
        fun h => hy (geo_cut_support V (b := b) (U := ∅) (by simp) h).1
      rw [geoTangentialDiv_zero D e S hz,norm_zero]
      unfold h
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => div_nonneg hc.le (hr i).le) _)
  refine (norm_integral_le_of_norm_le hint (ae_of_all μ hbound)).trans ?_
  unfold h
  rw [integral_const_mul,integral_finsetSum s (fun i _ => hi i),mul_assoc
    ((finrank ℝ E : ℝ) * M)]
  conv_rhs => rhs; rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    geoCutCost_integral hvc.isCompact hB hg hc (a i) (hr i)) (by positivity)

end
end Bogomolov