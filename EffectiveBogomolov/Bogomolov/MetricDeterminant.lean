import Bogomolov.MetricCofactor

/-! A periodic determinant integral. Arbitrary constant rows can be
perturbed by complex gradients of periodic functions, without changing
the integral of the determinant over a bounded fundamental cell. -/

open Matrix MeasureTheory
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {Γ : AddSubgroup E} {f : E → ℂ}
    (a b : ι → E) (A : ι → ι → E → ℂ)
    (C : Matrix ι ι ℂ) (F : ι → E → ℂ)

def metricPartialMatrix (s : Finset ι) (i j : ι) : E → ℂ :=
  if i ∈ s then fun x => C i j + metricPartial (a j) (b j) (F i) x else fun _ => C i j

omit [Fintype ι] in
theorem metricPartialMatrix_periodic (hF : ∀ i, MetricPeriodic Γ (F i)) (s : Finset ι)
    (i j : ι) : MetricPeriodic Γ (metricPartialMatrix a b C F s i j) := by
  unfold metricPartialMatrix
  split
  · exact (MetricPeriodic.const Γ _).add ((hF i).partial _ _)
  · exact MetricPeriodic.const Γ _

omit [Fintype ι] in
theorem metricPartialMatrix_closed (hF : ∀ i, MetricPeriodic Γ (F i)) (s : Finset ι) :
    metricClosedRows a b (metricPartialMatrix a b C F s) := by
  intro i j k x
  unfold metricPartialMatrix
  split
  · rw [metricPartial_add _ _ (MetricPeriodic.const Γ _) ((hF i).partial _ _),
      metricPartial_add _ _ (MetricPeriodic.const Γ _) ((hF i).partial _ _),
      metricPartial_const,metricPartial_const,metricPartial_comm (hF i)]
  · rw [metricPartial_const,metricPartial_const]

theorem metricPartialMatrix_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (x : E) :
    let M := metricMatrixAt (metricPartialMatrix a b C F s) x
    (metricMatrixAt (metricPartialMatrix a b C F (insert i s)) x).det =
      M.det + (M.updateRow i (metricRow a b (F i) x)).det := by
  let M := metricMatrixAt (metricPartialMatrix a b C F s) x
  have he : metricMatrixAt (metricPartialMatrix a b C F (insert i s)) x =
      M.updateRow i (M i + metricRow a b (F i) x) := by
    ext k j
    by_cases h : k = i
    · subst k
      rw [Matrix.updateRow_self]
      simp [M,metricMatrixAt,metricPartialMatrix,metricRow,hi]
    · rw [Matrix.updateRow_ne h]
      simp [M,metricMatrixAt,metricPartialMatrix,h]
  rw [he,Matrix.det_updateRow_add,Matrix.updateRow_eq_self]

omit [Fintype ι] [DecidableEq ι] in
theorem metricMatrixAt_continuous (hA : ∀ i j, MetricPeriodic Γ (A i j)) :
    Continuous (metricMatrixAt A) :=
  continuous_pi fun i => continuous_pi fun j => (hA i j).1.continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} (hs : Bornology.IsBounded S)

include hs in
theorem metric_det_row_integrable (hA : ∀ i j, MetricPeriodic Γ (A i j))
    (i : ι) (hf : MetricPeriodic Γ f) :
    IntegrableOn
      (fun x => ((metricMatrixAt A x).updateRow i (metricRow a b f x)).det) S μ := by
  apply metric_integrable_bounded _ hs
  apply Continuous.matrix_det
  apply continuous_pi
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Matrix.updateRow_self]
    exact continuous_pi fun j => (hf.partial (a j) (b j)).1.continuous
  · simp only [Matrix.updateRow_ne hk]
    exact continuous_pi fun j => (hA k j).1.continuous

variable [Countable Γ] (hS : IsAddFundamentalDomain Γ S μ)
include hs hS

theorem metric_det_row_integral (hA : ∀ i j, MetricPeriodic Γ (A i j))
    (hc : metricClosedRows a b A) (i : ι) (hf : MetricPeriodic Γ f) :
    (∫ x in S, ((metricMatrixAt A x).updateRow i (metricRow a b f x)).det ∂μ) = 0 := by
  have hh (σ : Equiv.Perm ι) := hf.mul (metricCofactor_periodic A hA i σ)
  simp_rw [metric_det_divergence a b A hA hc i hf]
  rw [integral_finsetSum _ (fun σ _ =>
    (((hh σ).partial (a (σ i)) (b (σ i))).integrable hs).const_mul (metricSign σ))]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_const_mul,(hh σ).partial_integral hS hs,mul_zero]

theorem metric_det_partial_integral (hF : ∀ i, MetricPeriodic Γ (F i)) (s : Finset ι) :
    (∫ x in S, (metricMatrixAt (metricPartialMatrix a b C F s) x).det ∂μ) =
      μ.real S • C.det := by
  induction s using Finset.induction_on with
  | empty =>
    have he (x : E) : metricMatrixAt (metricPartialMatrix a b C F ∅) x = C := by
      ext; simp [metricMatrixAt,metricPartialMatrix]
    simp_rw [he]
    rw [setIntegral_const]
  | @insert i s hi ih =>
    let T := metricPartialMatrix a b C F s
    have ht := metricPartialMatrix_periodic a b C F hF s
    have h₁ : IntegrableOn (fun x => (metricMatrixAt T x).det) S μ :=
      metric_integrable_bounded (metricMatrixAt_continuous T ht).matrix_det hs
    have h₂ := metric_det_row_integrable a b T (μ := μ) hs ht i (hF i)
    simp_rw [metricPartialMatrix_insert a b C F hi]
    rw [integral_add h₁ h₂,metric_det_row_integral a b T hs hS ht
      (metricPartialMatrix_closed a b C F hF s) i (hF i),add_zero]
    exact ih

theorem metric_det_integral (hF : ∀ i, MetricPeriodic Γ (F i)) :
    (∫ x in S, (Matrix.of fun i j => C i j + metricPartial (a j) (b j) (F i) x).det ∂μ) =
      μ.real S • C.det := by
  simpa only [metricPartialMatrix,metricMatrixAt,Finset.mem_univ,↓reduceIte] using
    metric_det_partial_integral a b C F hs hS hF Finset.univ

end
end Bogomolov
