import Bogomolov.MetricVerticalIndex
import Bogomolov.MetricExtSquare

/-! The arithmetic index on the entire archimedean vertical subspace
of the metric extension. The horizontal contribution to this restriction
is identically zero. -/

open NumberField
namespace Bogomolov
noncomputable section

variable {E X K ι κ L A : Type*} [Field K] [NumberField K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup L] [Module ℝ L]
    (M : InfinitePlace K → TorusSample E X ι κ)
    (J : InfinitePlace K → E ≃ₗᵢ[ℝ] E) (q : ι → ℝ) (D r : ℝ)
    (H : TripleForm L) (l : MetricSlot ι → L)
    (hJ : ∀ v z, J v (J v z) = -z) (hp : ∀ v, (M v).complexPlanes (J v))
    (j : ι) {t : ℝ}

def verticalMoment (f g : SquareTest M) (t : ℝ) :=
  archMean fun v => (M v).verticalSigned (J v) (band q j) D r t (f.val v) (g.val v)

theorem verticalMoment_symmetrize (f g : SquareTest M) (t : ℝ) :
    secondVariation M J q D r f g (.axis j) + t * secondVariation M J q D r f g (.off j) =
      (verticalMoment M J q D r j f g t + verticalMoment M J q D r j g f t)/2 := by
  unfold secondVariation archVertical verticalMoment archMean TorusSample.verticalSigned
  simp only [TorusSample.verticalLog_eq,TorusSample.slotMatrix,testCurvature,mul_add,
    Finset.sum_add_distrib,mul_left_comm (_:ℝ) t,← Finset.mul_sum]
  ring

include hJ hp in
theorem verticalMoment_nonpos (s : Finset A) (a : A → ℝ) (f : A → SquareTest M)
    (ht : |t| ≤ 1) :
    (∑ i ∈ s, ∑ k ∈ s, a i * (a k * verticalMoment M J q D r j (f i) (f k) t)) ≤ 0 := by
  unfold verticalMoment archMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_nonpos
  intro v _
  have h := (M v).vertical_index (J v) (band q j) s a (fun i => (f i).val v)
    D r (hJ v) (hp v) ht (fun i => (f i).property v)
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (archWeight_pos v).le h)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem verticalMoment_expansion (s : Finset A) (a : A → ℝ) (f : A → SquareTest M) (t : ℝ) :
    let W := ∑ i ∈ s, a i • (metricVert (f i) : SquareSpan M)
    (squareMetricExtension M J q D r H l).ar W W
      (metricHoriz (.axis j) + t • metricHoriz (.off j)) =
      ∑ i ∈ s, ∑ k ∈ s, a i * (a k * verticalMoment M J q D r j (f i) (f k) t) := by
  let B (i k : A) := a i * (a k * verticalMoment M J q D r j (f i) (f k) t)
  have h : (∑ i ∈ s, ∑ k ∈ s, B k i) = ∑ i ∈ s, ∑ k ∈ s, B i k := Finset.sum_comm
  have he (i k : A) : a k * (a i * (secondVariation M J q D r (f i) (f k) (.axis j) +
      t * secondVariation M J q D r (f i) (f k) (.off j))) = (B i k + B k i) / 2 := by
    rw [verticalMoment_symmetrize]
    unfold B
    ring
  dsimp only
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  simp only [map_add,map_smul,smul_eq_mul,squareMetricExtension_second]
  simp_rw [he,← Finset.sum_div,Finset.sum_add_distrib,h,add_self_div_two]
  rfl

include hJ hp in
theorem squareMetric_vertical_index (s : Finset A) (a : A → ℝ) (f : A → SquareTest M)
    (ht : |t| ≤ 1) :
    let W := ∑ i ∈ s, a i • (metricVert (f i) : SquareSpan M)
    (squareMetricExtension M J q D r H l).ar W W
      (metricHoriz (.axis j) + t • metricHoriz (.off j)) ≤ 0 := by
  exact (verticalMoment_expansion M J q D r H l j s a f t).trans_le
    (verticalMoment_nonpos M J q D r hJ hp j s a f ht)

def verticalPart : MetricSpan ι A →ₗ[ℝ] (A →₀ ℝ) :=
  Finsupp.linearCombination ℝ (Sum.elim (fun _ => 0) metricGenerator)

omit [Fintype ι] in
theorem metric_span_split (x : MetricSpan ι A) :
    x = metricErase x + Finsupp.linearCombination ℝ metricVert (verticalPart x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,map_add,add_add_add_comm,← ha,← hb]
  | single c r =>
    cases c <;> simp [metricErase,verticalPart,metricHoriz,metricGenerator,
      metricVert,Finsupp.smul_single]

include hJ hp in
theorem squareMetric_vertical_kernel (ht : |t| ≤ 1) (x : SquareSpan M) (hx : metricErase x = 0) :
    (squareMetricExtension M J q D r H l).ar x x
      (metricHoriz (.axis j) + t • metricHoriz (.off j)) ≤ 0 := by
  have he := metric_span_split x
  rw [hx,zero_add,Finsupp.linearCombination_apply,Finsupp.sum] at he
  let a := verticalPart x
  have h := squareMetric_vertical_index M J q D r H l hJ hp j a.support a id ht
  rw [he]
  exact h

end
end Bogomolov
