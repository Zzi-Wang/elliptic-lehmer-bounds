import Bogomolov.MetricSectionRate

/-! First variation of the Hilbert log-volume normalized by the
square of the section degree. This is a finite-dimensional identity
before any limit is taken. -/

open Set Filter Topology Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate ComplexOrder
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)
    (h : MetricSectionIndependent P S p) (t : ℝ)

def metricHilbertLog (S : Set A) (F : E → ℝ) (n : ℕ) (p : J → MvPolynomial I ℂ) (s : ℝ) :=
  metricLogGram (metricSectionGram H Q e S F s n p) / (n:ℝ)^2

include hQ hs hF hp in
theorem metricSectionLog_deriv_unit (hg : metricSectionGram H Q e S F t n p = 1) :
    HasDerivAt (fun s => metricLogGram (metricSectionGram H Q e S F s n p))
      ((n:ℝ) * ∫ x, F x * metricBergman H Q e F t n p x ∂metricCellMeasure H e S) t := by
  have h₀ := metricLogGram_deriv (G := fun s => metricSectionGram H Q e S F s n p) hg
    (metricSectionGram_deriv H Q hQ e hs F hF t hp)
  refine h₀.congr_deriv ?_
  rw [metricSectionRate_trace H Q hQ e hs F hF t hp,Complex.ofReal_re]
  ring

include hQ hs hF hp hper h in
theorem metricHilbertLog_deriv {Z : Matrix J J ℂ}
    (hZ : Zᴴ * metricSectionGram H Q e S F t n p * Z = 1) :
    HasDerivAt (metricHilbertLog H Q e S F n p)
      (∫ x, F x * (metricBergman H Q e F t n (metricChangeSections p Z) x / n)
        ∂metricCellMeasure H e S) t := by
  let q := metricChangeSections p Z
  have ht : metricSectionGram H Q e S F t n q = 1 :=
    (metricSectionGram_change H Q hQ e hs F hF t hp Z).trans hZ
  have hn : Z.det ≠ 0 := by
    intro hz
    have h' := metricOrthonormalize_det hZ
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h'
    exact zero_ne_one h'
  have hu := metricSectionLog_deriv_unit H Q hQ e hs F hF
    (metricChangeSections_homogeneous hp Z) t ht
  have he (s : ℝ) : metricLogGram (metricSectionGram H Q e S F s n q) + Real.log ‖Z.det‖ =
      metricLogGram (metricSectionGram H Q e S F s n p) := by
    rw [metricSectionGram_change H Q hQ e hs F hF s hp Z,
      metricLogGram_change (metricSectionGram_posDef H Q hQ e hs F hF hper s hp h) hn,
      sub_add_cancel]
  refine (((hu.add_const (Real.log ‖Z.det‖)).div_const ((n:ℝ)^2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrArg (· / (n:ℝ)^2) (he s).symm)).congr_deriv ?_
  simp_rw [← mul_div_assoc,integral_div]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

include hQ hs hF hp hper h in
theorem metricHilbertLog_differentiable :
    Differentiable ℝ (metricHilbertLog H Q e S F n p) := by
  intro s
  obtain ⟨Z,hZ,_⟩ := metricSectionGram_orthonormalize H Q hQ e hs F hF hper s hp h
  exact (metricHilbertLog_deriv H Q hQ e hs F hF hper hp h s hZ).differentiableAt

include hQ hs hF hp hper h in
theorem metricHilbertLog_deriv_bound {K : ℝ}
    (hK : ∀ᵐ x ∂metricCellMeasure H e S, ‖F x‖ ≤ K) :
    ‖deriv (metricHilbertLog H Q e S F n p) t‖ ≤ K * ((Fintype.card J:ℝ) / n) := by
  obtain ⟨Z,hZ,hz⟩ := metricSectionGram_orthonormalize H Q hQ e hs F hF hper t hp h
  rw [(metricHilbertLog_deriv H Q hQ e hs F hF hper hp h t hZ).deriv]
  let B := metricBergman H Q e F t n (metricChangeSections p Z)
  have hi : Integrable B (metricCellMeasure H e S) :=
    metricCellMeasure_integrable H e hs (hz.continuous hQ hF)
  have hu : ∀ᵐ x ∂metricCellMeasure H e S, ‖F x * (B x / n)‖ ≤ K*(B x/n) := by
    filter_upwards [hK] with x hx
    have hn : 0 ≤ B x / n := div_nonneg (metricBergman_nonneg _ _ _ _ _ _ _ _) (Nat.cast_nonneg _)
    rw [norm_mul,Real.norm_eq_abs (B x/n),abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hx hn
  have h₁ := norm_integral_le_of_norm_le ((hi.div_const (n:ℝ)).const_mul K) hu
  have he : (∫ x, B x ∂metricCellMeasure H e S) = (Fintype.card J : ℝ) := hz.mass hQ hs hF
  simpa only [integral_const_mul,integral_div,he] using h₁

variable {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (he : ∀ x y, inner ℝ (e x) (e y) = canonicalLevi H Q x y) (hd : dimension P S = 1)
    {q : ∀ k, κ k → MvPolynomial I ℂ} (hq : ∀ k j, (q k j).IsHomogeneous k)
    (hi : ∀ k, MetricSectionIndependent P S (q k))
    (hr : Tendsto (fun n => (Fintype.card (κ n):ℝ) / (n:ℝ)) atTop (𝓝 (geoMass H e S)))

include hQ hs hF hper he hd hq hi hr in
theorem metricHilbertLog_deriv_limit
    (hn : ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F t x) :
    Tendsto (fun k => deriv (metricHilbertLog H Q e S F k (q k)) t) atTop
      (𝓝 (∫ x, F x * metricCurveCurvature H e S F t x ∂metricCellMeasure H e S)) := by
  choose Z hZ hz using fun k => metricSectionGram_orthonormalize H Q hQ e hs F hF hper t
    (hq k) (hi k)
  have ht := metricBergmanDensity_test H Q hQ e he hs hd F hF hper t hz hr hn hF.continuous
  exact ht.congr' (Eventually.of_forall fun k =>
    (metricHilbertLog_deriv H Q hQ e hs F hF hper (hq k) (hi k) t (hZ k)).deriv.symm)

end
end Bogomolov
