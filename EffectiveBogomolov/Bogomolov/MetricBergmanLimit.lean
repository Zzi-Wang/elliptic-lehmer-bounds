import Bogomolov.MetricBergmanSum

/-! Strong asymptotics of the normalized Bergman density on a
possibly singular integral curve. The sharp estimate is local on
the regular locus. The uniform bound includes all singular points. -/

open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ a b, ⟪e a,e b⟫ = canonicalLevi H Q a b)
    {S : Set A} (hs : IntegralProper P S) (hd : dimension P S = 1)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) (t : ℝ)
    {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {p : ∀ n, J n → MvPolynomial I ℂ}
    (ho : ∀ n, MetricOrthonormal H Q e S F t n (p n))
    (hr : Tendsto (fun n => (Fintype.card (J n):ℝ) / (n:ℝ)) atTop (𝓝 (geoMass H e S)))
    (hn : ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F t x)

def metricBergmanDensity (p : ∀ n, J n → MvPolynomial I ℂ) (n : ℕ) (x : E) :=
  metricBergman H Q e F t n (p n) x / n

include hQ hs hF ho in
theorem metricBergmanDensity_integrable (n : ℕ) :
    Integrable (metricBergmanDensity H Q e F t p n) (metricCellMeasure H e S) :=
  (metricCellMeasure_integrable H e hs ((ho n).continuous hQ hF)).div_const _

include hQ he hs hd hF hp ho in
theorem metricBergmanDensity_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ᵐ x ∂metricCellMeasure H e S, metricBergmanDensity H Q e F t p n x ≤ C := by
  obtain ⟨C,hC,h⟩ := geo_weighted_curve_mean H Q hQ e he S hs F hF hp hd |t|
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n h₀
  filter_upwards [metricCellMeasure_mem H e hs] with x hx
  exact (div_le_iff₀ (Nat.cast_pos.mpr h₀)).mpr
    ((ho n).bergman_bound hQ x (by positivity) (fun p hp' => h t le_rfl n h₀ p hp' x hx.2))

include hQ he hs hd hF hp ho hn in
theorem metricBergmanDensity_upper :
    ∀ᵐ x ∂metricCellMeasure H e S, ∀ C > metricCurveCurvature H e S F t x,
      ∀ᶠ n in atTop, metricBergmanDensity H Q e F t p n x ≤ C := by
  filter_upwards [metricCellMeasure_regular H e hs,hn] with x hx hx'
  intro C hc
  have hC := hx'.trans_lt hc
  filter_upwards [metricCurve_pointwise_upper H Q hQ e he hs hd F hF hp t hx hC hc,
    eventually_gt_atTop 0] with n h₁ h₀
  exact (div_le_iff₀ (Nat.cast_pos.mpr h₀)).mpr ((ho n).bergman_bound hQ x (by positivity) h₁)

include hQ he hs hd hF hp ho hr in
theorem metricBergmanDensity_mass :
    Tendsto (fun n => ∫ x, metricBergmanDensity H Q e F t p n x ∂metricCellMeasure H e S)
      atTop (𝓝 (∫ x, metricCurveCurvature H e S F t x ∂metricCellMeasure H e S)) := by
  have hJ : GeoHermitian H.toKummerPresentation e := by
    intro u
    rw [← canonicalRotation_apply H Q e he,LinearIsometryEquiv.norm_map]
  rw [metricCurveCurvature_total H e hJ hs hF hp t,metricCellMeasure_mass H e hd]
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [metricBergmanDensity]
  rw [integral_div,(ho n).mass hQ hs hF]

include hQ he hs hd hF hp ho hr hn in
theorem metricBergmanDensity_limit :
    Tendsto (fun n => ∫ x, |metricBergmanDensity H Q e F t p n x -
      metricCurveCurvature H e S F t x| ∂metricCellMeasure H e S) atTop (𝓝 0) := by
  have _ := metricCellMeasure_finite H e hs
  obtain ⟨C,hC,h⟩ := metricBergmanDensity_bound H Q hQ e he hs hd F hF hp t ho
  exact metricDensity_limit (metricBergmanDensity_integrable H Q hQ e hs F hF t ho)
    (metricCurveCurvature_integrable H e hs hF t) hn hC.le h
    (metricBergmanDensity_upper H Q hQ e he hs hd F hF hp t ho hn)
    (metricBergmanDensity_mass H Q hQ e he hs hd F hF hp t ho hr)

include hQ he hs hd hF hp ho hr hn in
theorem metricBergmanDensity_test {G : E → ℝ} (hG : Continuous G) :
    Tendsto (fun n => ∫ x, G x * metricBergmanDensity H Q e F t p n x ∂metricCellMeasure H e S)
      atTop (𝓝 (∫ x, G x * metricCurveCurvature H e S F t x ∂metricCellMeasure H e S)) := by
  obtain ⟨_,_,h⟩ := metricCellMeasure_bound H e hs hG
  exact metricDensity_test (metricBergmanDensity_integrable H Q hQ e hs F hF t ho)
    (metricCurveCurvature_integrable H e hs hF t)
    (metricBergmanDensity_limit H Q hQ e he hs hd F hF hp t ho hr hn)
    hG.measurable.aestronglyMeasurable h

end
end Bogomolov
