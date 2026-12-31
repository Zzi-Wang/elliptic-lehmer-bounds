import Bogomolov.GeoTanCurrent

/-! Removal of a Hausdorff-null exceptional set for a bounded
differential functional with polynomial volume growth. -/
namespace Bogomolov
open Set Filter Topology Metric Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem GeoCurrent.cut_bound {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (J : GeoCurrent μ W)
    {V : E → W} (hv : ContDiff ℝ 1 V) (hvc : HasCompactSupport V)
    {M : ℝ} (hM : 0 ≤ M) (hv₁ : ∀ x, ‖V x‖ ≤ M) (hv₂ : ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    {B : ℝ≥0∞} {n : ℕ} (hB : B < ⊤)
    (hg : ∀ z : E, ∀ r : ℝ, 0 < r → μ (ball z r ∩ tsupport V) ≤
      B * ENNReal.ofReal r ^ (n+1))
    {c : ℝ} (hc : 0 < c) {a : ℕ → E} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    {s : Finset ℕ} {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    (he : ∀ y, geoCutError b y ≤
      ∑ i ∈ s, (ball (a i) (3*r i)).indicator (fun _ => c / r i) y) :
    ‖J.test (V-b • V)‖ ≤
      (J.bound * M * (B.toReal * c * 3^(n+1))) * ∑ i ∈ s, (r i)^n := by
  classical
  have _ := J.nonneg
  let C := fun i => geoCutCost (tsupport V) c (a i) (r i)
  have hi (i) : Integrable (C i) μ := geoCutCost_integrable hvc.isCompact _ _ _
  let h := fun y => (J.bound * M) * ∑ i ∈ s, C i y
  have hint : Integrable h μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  have hbound : ∀ᵐ y ∂μ, ‖J.field y (fderiv ℝ (V-b • V) y)‖ ≤ h y := by
    filter_upwards [J.bounded] with y hyb
    by_cases hy : y ∈ tsupport V
    · apply (hyb _).trans
      have h' : geoCutError b y ≤ ∑ i ∈ s, C i y := by
        simpa only [C,geoCutCost,Set.indicator_apply,mem_inter_iff,hy,and_true] using he y
      have hd := geo_test_cut_derivative (hb.differentiable one_ne_zero y)
        (hv.differentiable one_ne_zero y) (hv₁ y) (hv₂ y)
      unfold h
      rw [mul_assoc,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right h' hM))
        (by positivity)
    · have hz : y ∉ tsupport (V - b • V) :=
        fun h => hy (geo_test_cut_support V (b := b) (U := ∅) (by simp) h).1
      rw [J.off_support hz,norm_zero]
      unfold h
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => div_nonneg hc.le (hr i).le) _)
  refine (norm_integral_le_of_norm_le hint hbound).trans ?_
  unfold h
  rw [integral_const_mul,integral_finsetSum s (fun i _ => hi i),mul_assoc
    (J.bound * M)]
  conv_rhs => rhs; rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    geoCutCost_integral hvc.isCompact hB hg hc (a i) (hr i)) (by positivity)


theorem GeoCurrent.remove [FiniteDimensional ℝ E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (J : GeoCurrent μ W) {Z : Set E} (hz : IsClosed Z) {n : ℕ} (hn : 0 < n)
    (hnull : Measure.hausdorffMeasure (n:ℝ) Z = 0)
    (hoff : ∀ f : E → W, ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x ∈ tsupport f, x ∉ Z) → J.test f = 0)
    {V : E → W} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hg : ∀ z : E, ∀ r : ℝ, 0 < r → μ (ball z r ∩ tsupport V) ≤
      B * ENNReal.ofReal r ^ (n+1)) : J.test V = 0 := by
  have hK := hc.isCompact.inter_right hz
  have hz' := measure_mono_null (inter_subset_right (s := tsupport V)) hnull
  obtain ⟨M₁,h₁⟩ := hc.exists_bound_of_continuous hv.continuous
  obtain ⟨M₂,h₂⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv one_ne_zero)
  let M := max M₁ M₂
  have hM : 0 ≤ M := (norm_nonneg _).trans ((h₁ 0).trans (le_max_left _ _))
  obtain ⟨c,hc',hcut⟩ := geo_cut_finite E
  let C := J.bound * M * (B.toReal * c * 3^(n+1))
  have hC : 0 ≤ C := by have := J.nonneg; unfold C; positivity
  have hbound (ε : ℝ) (hε : 0 < ε) : ‖J.test V‖ ≤ C * ε := by
    obtain ⟨s,x,r,hr,hr',hcov,hsum⟩ := geo_small_cover hK hn hz' hε
    obtain ⟨b,hb,_,h0,he'⟩ := hcut x r hr hr' s
    have ho : IsOpen (⋃ i ∈ s, ball (x i) (r i)) :=
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hf : J.test (b • V) = 0 := by
      refine hoff _ (hb.smul hv) hc.smul_left fun y hy hy' => ?_
      have ho' := ho.mem_nhds (hcov ⟨tsupport_smul_subset_right b V hy,hy'⟩)
      apply (show y ∉ tsupport (b • V) from ?_) hy
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [ho'] with z hz
      change b z • V z = 0
      rw [h0 z hz,zero_smul]
    have he := J.test_sub hv (hb.smul hv) hc hc.smul_left
    rw [hf,sub_zero] at he
    rw [← he]
    exact (J.cut_bound hv hc hM (fun y => (h₁ y).trans (le_max_left _ _))
      (fun y => (h₂ y).trans (le_max_right _ _)) hB hg hc' hr hb he').trans
      (mul_le_mul_of_nonneg_left hsum.le hC)
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => C * ε) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact norm_le_zero_iff.mp (ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε))

end
end Bogomolov