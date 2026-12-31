import Bogomolov.MetricGaugeBounds

/-! Asymptotic equality of the two changes of metric, the first
computed with sup unit determinants and the second with Hilbert
determinants. The resulting variation is a quadratic polynomial. -/

open Set Filter Topology Module MeasureTheory MvPolynomial Matrix Real
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

theorem metric_rank_log_limit {r : ℕ → ℕ} {D : ℝ}
    (hr : Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 D)) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n => (r n:ℝ)/2 * Real.log (C*n)/(n:ℝ)^2) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => Real.log n/n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₂ := (arith_const_div (Real.log C)).add h₁
  have h := (hr.div_const 2).mul h₂
  rw [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_mul hC.ne' (Nat.cast_ne_zero.mpr hn.ne')]
  field_simp

theorem metric_rank_comparison {r : ℕ → ℕ} {D C B : ℝ} {a b : ℕ → ℝ}
    (hr : Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 D)) (hD : 0 ≤ D)
    (hC : 0 < C) (hB : 0 < B)
    (hl : ∀ n : ℕ, 0 < n → -(r n:ℝ)/2 * Real.log (C*n) ≤ a n - b n)
    (hu : ∀ n : ℕ, a n - b n ≤ (r n:ℝ)/2 * Real.log (((r n:ℝ)+1)*B)) :
    Tendsto (fun n => a n/(n:ℝ)^2 - b n/(n:ℝ)^2) atTop (𝓝 0) := by
  have h := (metric_rank_log_limit hr hC).neg
  rw [neg_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h
    (metric_rank_log_limit hr (C := (D+2)*B) (by positivity)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sub_div,← neg_div,← neg_mul,← neg_div]
    exact div_le_div_of_nonneg_right (hl n hn) (by positivity)
  · filter_upwards [hr.eventually (gt_mem_nhds (show D < D+1 by linarith)),
      eventually_gt_atTop 0] with n hn hn'
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (hu n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    have h₁ := (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn
    rw [mul_right_comm (D+2)]
    exact mul_le_mul_of_nonneg_right (by linarith) hB.le

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)
    {S : Set A} (hs : IntegralProper P S) (hd : dimension P S = 1)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    {q : ∀ k, κ k → MvPolynomial I ℂ} (hq : ∀ k i, (q k i).IsHomogeneous k)
    (hi : ∀ k, MetricSectionIndependent P S (q k))
    (hr : Tendsto (fun n => (Fintype.card (κ n):ℝ) / (n:ℝ)) atTop (𝓝 (geoMass H e S)))

include he hd hr in
theorem metricGauge_Hilbert (t : ℝ) :
    Tendsto (fun k => (metricSectionGauge H Q e F t hQ hs hF hper (hq k) (hi k)).logDet /
      (k:ℝ)^2 - metricHilbertLog H Q e S F k (q k) t) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := geo_weighted_curve_mean H Q hQ e he S hs F hF hper hd |t|
  apply metric_rank_comparison hr (geoMass_pos H e hs).le hC
    (B := (metricCellMeasure H e S).real univ + 1) (by positivity)
  · exact fun k hk => metricGauge_lower H Q hQ e hs F hF hper t (hq k) (hi k)
      (mul_pos hC (Nat.cast_pos.mpr hk)) (h t le_rfl k hk)
  · exact fun k => metricGauge_upper H Q hQ e hs F hF hper t (hq k) (hi k)

include he hd hr in
theorem metricGauge_variation {t : ℝ}
    (hn : ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F t x) :
    Tendsto (fun k =>
      ((metricSectionGauge H Q e F t hQ hs hF hper (hq k) (hi k)).logDet -
        (metricSectionGauge H Q e F 0 hQ hs hF hper (hq k) (hi k)).logDet) / (k:ℝ)^2)
      atTop (𝓝 (metricCurveVariation H e S F t)) := by
  have h₁ := metricGauge_Hilbert H Q hQ e he hs hd F hF hper hq hi hr t
  have h₂ := metricGauge_Hilbert H Q hQ e he hs hd F hF hper hq hi hr 0
  have h₃ := metricHilbertLog_limit H Q hQ e he hs hd F hF hper hq hi hr hn
  have h := (h₁.sub h₂).add h₃
  rw [sub_zero,zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => by dsimp; ring)

end
end Bogomolov
