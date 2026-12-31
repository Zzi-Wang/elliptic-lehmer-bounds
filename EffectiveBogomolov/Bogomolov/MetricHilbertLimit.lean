import Bogomolov.MetricHilbertVariation

/-! Quadratic variation of the logarithmic Hilbert determinant on a
curve. The two endpoints are joined by the line segment of weights.
Only the positivity at the final endpoint needs checking. -/

open Set Filter Topology Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

theorem metric_variation_limit {f : ℕ → ℝ → ℝ} {t a b C : ℝ}
    (hf : ∀ k, Differentiable ℝ (f k)) (hc : ∀ᶠ k in atTop, ∀ x, ‖deriv (f k) x‖ ≤ C)
    (h : ∀ s ∈ uIcc 0 t, Tendsto (fun k => deriv (f k) s) atTop (𝓝 (a+s*b))) :
    Tendsto (fun k => f k t - f k 0) atTop (𝓝 (t*a + t^2/2*b)) := by
  have hC : IntervalIntegrable (fun _ => C) volume 0 t := intervalIntegrable_const
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun k => deriv (f k)) (f := fun s => a+s*b) (fun _ => C)
    (Eventually.of_forall fun k => (measurable_deriv _).aestronglyMeasurable)
    (hc.mono fun k hk => ae_of_all _ fun x _ => hk x) hC
    (ae_of_all _ fun s hs => h s (uIoc_subset_uIcc hs))
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_mul_const,
    integral_id,zero_pow (by decide : 2 ≠ 0),sub_zero] at hi
  refine hi.congr' (hc.mono fun k hk => ?_)
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hf k x)
    (hC.mono_fun' (measurable_deriv _).aestronglyMeasurable (ae_of_all _ hk))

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
    {t : ℝ} (hn : ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F t x)

def metricCurveWeightEnergy (S : Set A) (F : E → ℝ) :=
  ∫ x, F x * (geoTangentialDiv H e S (∇ F) x / (2*Real.pi)) ∂metricCellMeasure H e S

def metricCurveVariation (S : Set A) (F : E → ℝ) (t : ℝ) :=
  t * (∫ x, F x ∂metricCellMeasure H e S) + t^2/2 * metricCurveWeightEnergy H e S F

include hs hF in
theorem metricCurveCurvature_test (s : ℝ) :
    (∫ x, F x * metricCurveCurvature H e S F s x ∂metricCellMeasure H e S) =
      (∫ x, F x ∂metricCellMeasure H e S) + s * metricCurveWeightEnergy H e S F := by
  obtain ⟨K,_,hK⟩ := metricCellMeasure_bound H e hs hF.continuous
  have hf := metricCellMeasure_integrable H e hs hF.continuous
  have ha := ((metricCurve_laplacian_integrable H e hs hF).div_const (2*Real.pi)).bdd_mul
    hF.continuous.measurable.aestronglyMeasurable hK
  simp only [metricCurveCurvature,mul_add,mul_one,mul_left_comm (F _) s]
  rw [integral_add hf (ha.const_mul s),integral_const_mul]
  rfl

include hn in
theorem metricCurveCurvature_segment {s : ℝ} (h : s ∈ uIcc 0 t) :
    ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F s x := by
  filter_upwards [hn] with x hx
  let a := geoTangentialDiv H e S (∇ F) x / (2*Real.pi)
  change 0 ≤ 1 + s*a
  change 0 ≤ 1 + t*a at hx
  rcases mem_uIcc.mp h with hs|hs <;> rcases le_total a 0 with ha|ha
  · linarith [mul_le_mul_of_nonpos_right hs.2 ha]
  · exact add_nonneg zero_le_one (mul_nonneg hs.1 ha)
  · exact add_nonneg zero_le_one (mul_nonneg_of_nonpos_of_nonpos hs.2 ha)
  · linarith [mul_le_mul_of_nonneg_right hs.1 ha]

include hQ he hs hd hF hper hq hi hr hn in
theorem metricHilbertLog_limit :
    Tendsto (fun k => metricHilbertLog H Q e S F k (q k) t - metricHilbertLog H Q e S F k (q k) 0)
      atTop (𝓝 (metricCurveVariation H e S F t)) := by
  obtain ⟨K,hK,hK'⟩ := metricCellMeasure_bound H e hs hF.continuous
  refine metric_variation_limit (f := fun k => metricHilbertLog H Q e S F k (q k))
    (C := K * (geoMass H e S + 1))
    (fun k => metricHilbertLog_differentiable H Q hQ e hs F hF hper (hq k) (hi k)) ?_ ?_
  · filter_upwards [hr.eventually (gt_mem_nhds (show geoMass H e S < geoMass H e S + 1 by
      linarith))] with k hk
    intro s
    exact (metricHilbertLog_deriv_bound H Q hQ e hs F hF hper (hq k) (hi k) s hK').trans
      (mul_le_mul_of_nonneg_left (le_of_lt hk) hK)
  · intro s hst
    rw [← metricCurveCurvature_test H e hs F hF s]
    exact metricHilbertLog_deriv_limit H Q hQ e hs F hF hper s he hd hq hi hr
      (metricCurveCurvature_segment H e F hn hst)

end
end Bogomolov
