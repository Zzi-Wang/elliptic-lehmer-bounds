import Bogomolov.MetricScaledEval

/-! Evaluation in an orthonormal family of homogeneous sections.
The diagonal of the reproducing kernel is the squared operator norm
of the evaluation functional. -/

open Set Filter Topology Module MeasureTheory MvPolynomial
open scoped ComplexConjugate
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}
    (F : E → ℝ) (t : ℝ) {n : ℕ} {p : J → MvPolynomial I ℂ}

structure MetricOrthonormal (S : Set A) (F : E → ℝ) (t : ℝ) (n : ℕ)
    (p : J → MvPolynomial I ℂ) : Prop where
  homogeneous : ∀ j, (p j).IsHomogeneous n
  norm : ∀ z : J → ℂ, (∫ x, geoWeightedSection H Q e F t (metricCoefSum p z) n x
    ∂metricCellMeasure H e S) = ∑ j, ‖z j‖^2

def metricBergman (n : ℕ) (p : J → MvPolynomial I ℂ) (x : E) :=
  ∑ j, geoWeightedSection H Q e F t (p j) n x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metricBergman_nonneg (n : ℕ) (p : J → MvPolynomial I ℂ) (x : E) :
    0 ≤ metricBergman H Q e F t n p x := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {H Q e F t}

theorem MetricOrthonormal.integral (h : MetricOrthonormal H Q e S F t n p) (i : J) :
    (∫ x, geoWeightedSection H Q e F t (p i) n x ∂metricCellMeasure H e S) = 1 := by
  classical
  have hh := h.norm (Pi.single i (1:ℂ))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => by
    simp [hji])] at hh
  simpa [metricCoefSum,Pi.single_apply] using hh

include hQ in
theorem MetricOrthonormal.bergman_bound (h : MetricOrthonormal H Q e S F t n p)
    (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : MvPolynomial I ℂ, s.IsHomogeneous n →
      geoWeightedSection H Q e F t s n x ≤ C *
        ∫ y, geoWeightedSection H Q e F t s n y ∂metricCellMeasure H e S) :
    metricBergman H Q e F t n p x ≤ C := by
  let v := fun i => metricScaledEval H Q e F t n x (p i)
  let z := fun i => conj (v i)
  let B := metricBergman H Q e F t n p x
  have hv (i) : ‖v i‖^2 = geoWeightedSection H Q e F t (p i) n x :=
    metricScaledEval_sq H Q hQ e F t x (h.homogeneous i)
  have hsum : ∑ i, ‖z i‖^2 = B := by simp only [z,Complex.norm_conj,hv]; rfl
  have he : metricScaledEval H Q e F t n x (metricCoefSum p z) = (B:ℂ) := by
    rw [metricScaledEval_sum,← hsum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show z i = conj (v i) from rfl,Complex.norm_conj,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj,mul_comm]
  have h₀ : 0 ≤ B := metricBergman_nonneg H Q e F t n p x
  have hh := metricCoefSum_homogeneous h.homogeneous z
  have h₁ := hbound _ hh
  rw [← metricScaledEval_sq H Q hQ e F t x hh,he,Complex.norm_of_nonneg h₀,h.norm,hsum] at h₁
  rcases h₀.eq_or_lt with h'|h'
  · exact h'.symm.trans_le hC
  · rw [pow_two] at h₁
    exact le_of_mul_le_mul_right h₁ h'

variable (hs : IntegralProper P S) (hF : ContDiff ℝ 2 F)

include hQ hF in
theorem MetricOrthonormal.continuous (h : MetricOrthonormal H Q e S F t n p) :
    Continuous (metricBergman H Q e F t n p) :=
  continuous_finsetSum _ fun j _ =>
    (geoWeightedSection_smooth H Q hQ e F t (h.homogeneous j) hF).continuous

include hQ hs hF in
theorem MetricOrthonormal.mass (h : MetricOrthonormal H Q e S F t n p) :
    (∫ x, metricBergman H Q e F t n p x ∂metricCellMeasure H e S) = Fintype.card J := by
  unfold metricBergman
  rw [integral_finsetSum _ (fun i _ => metricCellMeasure_integrable H e hs
    (geoWeightedSection_smooth H Q hQ e F t (h.homogeneous i) hF).continuous)]
  simp [h.integral]

end
end Bogomolov
