import SchemeBridge.ArithLine
import Bogomolov.ArithAverageLimit

/-! Uniform local estimates along low cost cuts imply a global
arithmetic index inequality. Neither the fields of the cuts nor an
a priori limiting sequence of their averages need to be specified. -/
open Bogomolov NumberField Filter Topology Set
noncomputable section
namespace SchemeBridge

universe u v w
variable {A : Type v} {I : Type u} {F : Type w} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → F} {K : IntermediateField ℚ F} {m : ℕ}
    {D : ProjectiveMetricModel P K m} {H : PolarizedModel P}
    {S : Set A} {hs : IntegralProper P S} {v : InfinitePlace K}
    {i j : Fin (2*ambientDim P)} (R : SpectralPair D H hs v i j)
    (h : ActionField H K) (σ : Bool) (T : InfinitePlace K → MetricSquareTest P)
    (t : ℝ) (g : InfinitePlace K → ℝ)

def SpectralPair.lineClose (n k l l' : ℕ) (U : Set (A × A)) (ε : ℝ) :=
  let x := (R.left.scale n:ℝ)^2
  let y := (R.right.scale n:ℝ)^2
  let W := R.weights n
  ∀ p : InfinitePlace K, ∀ τ : F →+* ℂ, ∀ he : τ.comp K.val.toRingHom = p.embedding,
    |D.metricLineValue H h p he (R.left.op n) σ W k U (T p) (arithTwistScale W k x*t) /
      arithIndexScale W (dimension P S) k l l' x y - g p| ≤ ε

def SpectralPair.lineSlices (r n k : ℕ) (ε : ℝ) :=
  ∃ (V : Set A) (U : Set (A × A)) (l l' : ℕ) (c c' : ℝ),
    SparseFlag (orbitPair P k) S V r l c ∧
    SparseFlag (squareBase H (R.right.op n) (R.weights n) σ k) (V ×ˢ V) U 1 l' c' ∧
    c ≤ 1 ∧ c' ≤ 1 ∧ @IsClosed _ (zariski P) V ∧ @IsClosed _ (zariski (segreSquare P)) U ∧
    R.lineClose h σ T t g n k l l' U ε

variable [NumberField K] [IsTotallyComplex K] {T t g σ}

omit [IsTotallyComplex K] in
theorem SpectralPair.quotient_close {n k l l' : ℕ} {U : Set (A × A)} {ε : ℝ}
    (he : R.lineClose h σ T t g n k l l' U ε) :
    |R.lineQuotient h σ T t n k l l' U - archMean g| ≤ ε :=
  D.lineAverage_compare_scaled H h (R.left.op n) σ (R.weights n) k U T _ he

theorem SpectralPair.uniform_bound {r n : ℕ} {B μ : ℝ}
    (hr : dimension P S = 1+r) (ht : μ ∈ thresholds P 1 S)
    (hT : ∀ v, ContDiff ℝ 2 (T v))
    (hp : ∀ v, ∀ a ∈ geoPeriods (archFiberModel H v).squareModel
      (squareAxes (archFiberModel H v) (D.archAxes H v)), ∀ x, T v (a+x) = T v x)
    (hB : ∀ v x, |T v x| ≤ B)
    (hslices : ∀ ε > 0, ∀ᶠ k in atTop, R.lineSlices h σ T t g r n k ε) :
    archMean g ≤ R.weightedConstant v μ (|t| * B) n := by
  classical
  obtain ⟨e,he,hs₀⟩ := arith_vanishing_precision _ hslices
  obtain ⟨b,hb⟩ := eventually_atTop.mp hs₀
  unfold SpectralPair.lineSlices at hb
  choose! V U l l' c c' hcuts using hb
  have hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0) := by
    apply arith_graph_error_small (B := 1)
    exact (eventually_ge_atTop b).mono fun k hk =>
      ⟨(hcuts k hk).1.cost_nonneg,(hcuts k hk).2.2.1⟩
  have hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0) := by
    apply arith_graph_error_small (B := 1)
    exact (eventually_ge_atTop b).mono fun k hk =>
      ⟨(hcuts k hk).2.1.cost_nonneg,(hcuts k hk).2.2.2.1⟩
  refine R.closed_line_limit hT hp hB h hr ht hc hc'
    ((eventually_ge_atTop b).mono fun k hk => (hcuts k hk).1)
    ((eventually_ge_atTop b).mono fun k hk => (hcuts k hk).2.1)
    ((eventually_ge_atTop b).mono fun k hk => (hcuts k hk).2.2.2.2.1)
    ((eventually_ge_atTop b).mono fun k hk => (hcuts k hk).2.2.2.2.2.1) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [eventually_ge_atTop b] with k hk
  rw [Real.dist_eq]
  exact R.quotient_close h (hcuts k hk).2.2.2.2.2.2

end SchemeBridge
end
