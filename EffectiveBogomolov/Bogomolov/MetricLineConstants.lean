import Bogomolov.MetricLinePlace
import Bogomolov.ArithNormalizedIndex

/-! One interpolation length and one chart error suffice for every
iterate at fixed integral weights. The vertical parameter is multiplied
by the height scale, and the chart error disappears in the graph limit. -/

open Set Module NumberField Filter Topology
namespace Bogomolov
noncomputable section

theorem metricLength_exists (W : SquareWeights) (x t C : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, |arithTwistScale W k x * t| * C ≤
      Real.pi * (graphScale k * (2*(N:ℝ))) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|(W.a*x)*t| * C / (Real.pi*2))
  refine ⟨n+1,Nat.succ_pos _,fun k => ?_⟩
  have h : |(W.a*x)*t| * C ≤ (n+1:ℝ) * (Real.pi*2) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  rw [arithTwistScale,mul_assoc,abs_mul,abs_of_pos (graphScale_pos _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (graphScale_pos k).le).trans_eq (by push_cast; ring)

theorem metricLength_error_limit (N : ℕ) (a : ℝ) :
    Tendsto (fun k => (N:ℝ) * (2*(a+a)) / graphScale k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop graphScale_tendsto

theorem metricLength_test_size (W : SquareWeights) (k : ℕ) {x : ℝ} (hx : 0 < x) (t B : ℝ) :
    |arithTwistScale W k x * t| * B = arithTwistScale W k x * (|t| * B) := by
  have h : 0 < arithTwistScale W k x := by
    have := W.ha
    have := graphScale_pos k
    unfold arithTwistScale
    positivity
  rw [abs_mul,abs_of_pos h,mul_assoc]

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    [NumberField K] {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {T : InfinitePlace K → MetricSquareTest P}
    (hT : ∀ v, ContDiff ℝ 2 (T v))
    (hp : ∀ v, ∀ g ∈ geoPeriods (archFiberModel H v).squareModel
      (squareAxes (archFiberModel H v) (D.archAxes H v)), ∀ x, T v (g+x) = T v x)

omit [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [DecidableEq I] in
theorem ProjectiveMetricModel.metric_line_error (W : SquareWeights) (N : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ v : InfinitePlace K, metricNodeError (D.lift.map v.embedding) W N ≤ a := by
  obtain ⟨v,hv⟩ := Finite.exists_max (fun v : InfinitePlace K =>
    metricNodeError (D.lift.map v.embedding) W N)
  exact ⟨max 0 (metricNodeError (D.lift.map v.embedding) W N),le_max_left _ _,
    fun w => (hv w).trans (le_max_right _ _)⟩

include hT hp in
theorem ProjectiveMetricModel.metric_line_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, MetricSecondBound (T v) C := by
  choose c hc hc' using fun v => metricSecondBound_exists _ _ (hT v) (hp v)
  obtain ⟨v,hv⟩ := Finite.exists_max c
  exact ⟨c v,hc v,fun w x z => (hc' w x z).trans
    (mul_le_mul_of_nonneg_right (hv w) (sq_nonneg _))⟩

include hT hp in
theorem ProjectiveMetricModel.metric_line_constants (W : SquareWeights) (x t : ℝ) :
    ∃ (C : ℝ) (N : ℕ) (a : ℝ), 0 < N ∧ 0 ≤ a ∧
      (∀ v, MetricSecondBound (T v) C) ∧
      (∀ k, |arithTwistScale W k x * t| * C ≤ Real.pi * (graphScale k * (2*(N:ℝ)))) ∧
      (∀ v : InfinitePlace K, metricNodeError (D.lift.map v.embedding) W N ≤ a) ∧
      Tendsto (fun k => (N:ℝ) * (2*(a+a)) / graphScale k) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := D.metric_line_second H hT hp
  obtain ⟨N,hn,ht⟩ := metricLength_exists W x t C
  obtain ⟨a,ha,h⟩ := D.metric_line_error W N
  exact ⟨C,N,a,hn,ha,hc,ht,h,metricLength_error_limit N a⟩

end
end Bogomolov
