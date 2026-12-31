import SchemeBridge.MetricGauge
import SchemeBridge.SurfaceFive
import Bogomolov.GeoTanOrbitFlag
import Bogomolov.ArithOrientedTest
import Bogomolov.ArithNodeFields

/-! Every adjacent pair in the signed index uses actual arithmetic
coordinate systems and complex models over one finite extension.
Alignment of the complex embeddings permits a common torus at each
place of the smaller field. -/
open Bogomolov NumberField Filter Topology Set
noncomputable section
namespace SchemeBridge

universe u v w
variable {A : Type v} {I : Type u} {F : Type w} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → F} {K L : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P) (h : ActionField H K)
    (z : geoEndRing H) (σ : Bool) (W : SquareWeights) (k : ℕ)
    {X : Set (A × A)} (hc : @IsClosed _ (zariski (segreSquare P)) X)
    (hi : @IsIrreducible _ (zariski (segreSquare P)) X)
    (hd : dimension (segreSquare P) X = 1)
    {T : InfinitePlace K → MetricSquareTest P} {N : ℕ} {C B t a : ℝ}
    (hT : ∀ v, ContDiff ℝ 2 (T v))
    (hp : ∀ v, ∀ g ∈ geoPeriods (archFiberModel H v).squareModel
      (squareAxes (archFiberModel H v) (D.archAxes H v)), ∀ x, T v (g+x) = T v x)
    (hC : ∀ v, MetricSecondBound (T v) C) (hB : ∀ v x, |T v x| ≤ B)
    (ht : |t| * C ≤ Real.pi * (graphScale k * (2*(N:ℝ))))
    (hn : 0 < N)
    (ha : ∀ v : InfinitePlace K, metricNodeError (D.lift.map v.embedding) W N ≤ a)

include hc hi hd hT hp hC hB ht hn ha in
theorem line_tests_over [NumberField L] [IsTotallyComplex L]
    (hKL : K ≤ L) (hcharts : NodeCharts H z σ W k N X L) :
    SectionFamily.LineTests.{u,u,w} (squareLeft H z W σ k) (squareRight H z W k) X N
      (D.lineAverageOver H h z σ W k X T t hKL) (2*(a+a)) (|t| * B) := by
  classical
  intro i hi'
  obtain ⟨C₁,C₂,C₃⟩ := hcharts i hi'
  let τ := fun p : InfinitePlace L => (arithAbove hKL p).embedding
  have hτ (p) : InfinitePlace.mk ((τ p).comp L.val.toRingHom) = p := arithAbove_place hKL p
  choose E E' hpair he he' ht₁ ht₂ hb hb' hval using fun p : InfinitePlace L =>
    D.metric_line_pair H h (arithAbove hKL p).place (arithAbove hKL p).over z σ W k hc hi hd
      (hT _) (hp _) (hC _) (hB _) ht hn hi' (ha _)
  have heq := arithLocalGauge_entry hτ E E' C₁.chart C₂.chart C₃.chart
    (metricJoint_nonzero _ H.nonzero) (metricJoint_nonzero _ H.nonzero)
    (metricNode_sections H z σ W k N (i+2)) (metricNode_sections H z σ W k N i)
    hpair he he' ht₁ ht₂ hb hb' hval (fun v => metric_place_mass (E v))
      (fun v => metric_place_mass (E' v))
  exact heq

variable [NumberField K] [IsTotallyComplex K]

include hc hi hd hT hp hC hB ht hn ha in
theorem line_tests :
    SectionFamily.LineTests.{u,u,w} (squareLeft H z W σ k) (squareRight H z W k) X N
      (D.lineAverage H z σ W k X h T t) (2*(a+a)) (|t| * B) := by
  obtain ⟨L,hL,⟨_⟩,hcL,hcharts⟩ := arith_node_charts H z σ W k N X
    (arithCutField K (arith_slice (segreSquare P) X))
  rw [D.lineAverage_eq H z σ W k X h T t hL]
  exact line_tests_over D H h z σ W k hc hi hd hT hp hC hB ht hn ha _ hcharts


include hT hp hB in
theorem uniform_line_tests {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ∃ (N : ℕ) (δ : ℝ), 0 < N ∧ 0 ≤ δ ∧
      Tendsto (fun k => N * δ / graphScale k) atTop (𝓝 0) ∧
      ∀ (σ : Bool) (k : ℕ) {X : Set (A × A)},
        @IsClosed _ (zariski (segreSquare P)) X →
        @IsIrreducible _ (zariski (segreSquare P)) X →
        dimension (segreSquare P) X = 1 →
        SectionFamily.LineTests.{u,u,w} (squareLeft H z W σ k) (squareRight H z W k) X N
          (D.lineAverage H z σ W k X h T (arithTwistScale W k x*t)) δ
          (arithTwistScale W k x*(|t| * B)) := by
  obtain ⟨C,N,a,hN,ha,hC,ht,he,hl⟩ := D.metric_line_constants H hT hp W x t
  refine ⟨N,2*(a+a),hN,by positivity,hl,fun σ k X hc hi hd => ?_⟩
  rw [← metricLength_test_size W k hx t B]
  exact line_tests D H h z σ W k hc hi hd hT hp hC hB (ht k) hN he

variable {D H} {S : Set A} {hs : IntegralProper P S} {v : InfinitePlace K}
    {i j : Fin (2*ambientDim P)} (R : SpectralPair D H hs v i j)

def SpectralPair.lineQuotient (h : ActionField H K) (σ : Bool)
    (T : InfinitePlace K → MetricSquareTest P) (t : ℝ) (n k l l' : ℕ) (X : Set (A × A)) :=
  let x := (R.left.scale n:ℝ)^2
  let y := (R.right.scale n:ℝ)^2
  let W := R.weights n
  D.lineAverage H (R.left.op n) σ W k X h T (arithTwistScale W k x*t) /
    arithIndexScale W (dimension P S) k l l' x y

include hT hp hB in
theorem SpectralPair.line_limit (h : ActionField H K) {r n : ℕ}
    (hr : dimension P S = 1+r) {t μ A₀ : ℝ} (ht : μ ∈ thresholds P 1 S)
    {σ : Bool} {V : ℕ → Set A} {U : ℕ → Set (A × A)} {l l' : ℕ → ℕ} {c c' : ℕ → ℝ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0))
    (hf : ∀ᶠ k in atTop, SparseFlag (orbitPair P k) S (V k) r (l k) (c k))
    (hl : ∀ᶠ k in atTop, SparseFlag (squareBase H (R.right.op n) (R.weights n) σ k)
      (V k ×ˢ V k) (U k) 1 (l' k) (c' k))
    (hg : ∀ᶠ k in atTop, D.surfaceDegrees H hs v (R.left.op n) (R.right.op n)
      (R.weights n) σ k (V k))
    (hu : ∀ᶠ k in atTop, IntegralProper (segreSquare P) (U k) ∧ dimension (segreSquare P) (U k) = 1)
    (hL : Tendsto (fun k => R.lineQuotient h σ T t n k (l k) (l' k) (U k)) atTop (𝓝 A₀)) :
    A₀ ≤ R.weightedConstant v μ (|t| * B) n := by
  have hx : 0 < (R.left.scale n:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (R.left.positive n)) 2
  obtain ⟨N,δ,hn,hδ,hε,htest⟩ := uniform_line_tests D H h (R.left.op n) (R.weights n)
    hT hp hB hx t
  unfold SpectralPair.lineQuotient at hL
  rw [hr] at hL
  exact R.slice_limit hr ht hc hc' (N := fun _ => N) (δ := fun _ => δ) hε hf hl hg
    (Eventually.of_forall fun _ => hn) (Eventually.of_forall fun _ => hδ)
    (hu.mono fun k hk => htest σ k hk.1.closed hk.1.integral hk.2) hL

omit [NumberField K] [IsTotallyComplex K] in
theorem closed_surface_degrees (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (hs : IntegralProper P S)
    {r k l : ℕ} (hr : dimension P S = 1+r) {V : Set A}
    (hf : ProjectiveFlag (orbitPair P k) S V r l)
    (hV : @IsClosed _ (zariski P) V)
    (v : InfinitePlace K) (u w : geoEndRing H) (W : SquareWeights) (σ : Bool) :
    D.surfaceDegrees H hs v u w W σ k V := by
  have hv : IntegralProper P V := by
    refine ⟨hV,hf.orbit_integral H,fun he => hs.proper ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    exact hf.subset (by rw [he]; exact Set.mem_univ _)
  exact surface_degrees D H hv hs hr hf (hf.orbit_degree H hr).1 v u w W σ

theorem closed_square_proper (H : PolarizedModel P) (w : geoEndRing H) (W : SquareWeights)
    {r k l l' : ℕ} {σ : Bool} {V : Set A} {U : Set (A × A)} (hr : dimension P S = 1+r)
    (hf : ProjectiveFlag (orbitPair P k) S V r l)
    (hl : ProjectiveFlag (squareBase H w W σ k) (V ×ˢ V) U 1 l')
    (hU : @IsClosed _ (zariski (segreSquare P)) U) :
    IntegralProper (segreSquare P) U ∧ dimension (segreSquare P) U = 1 := by
  have hi := hl.integral
  rw [geo_square_topology] at hi
  have hd := square_cut_dimension H w W hf hl hr
  rw [geo_square_dimension _ _ _ _ _ hi] at hd
  exact ⟨arith_square_curve_proper H.nonzero hU hi hd,hd⟩

include hT hp hB in
theorem SpectralPair.closed_line_limit (h : ActionField H K) {r n : ℕ}
    (hr : dimension P S = 1+r) {t μ A₀ : ℝ} (ht : μ ∈ thresholds P 1 S)
    {σ : Bool} {V : ℕ → Set A} {U : ℕ → Set (A × A)} {l l' : ℕ → ℕ} {c c' : ℕ → ℝ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0))
    (hf : ∀ᶠ k in atTop, SparseFlag (orbitPair P k) S (V k) r (l k) (c k))
    (hl : ∀ᶠ k in atTop, SparseFlag (squareBase H (R.right.op n) (R.weights n) σ k)
      (V k ×ˢ V k) (U k) 1 (l' k) (c' k))
    (hV : ∀ᶠ k in atTop, @IsClosed _ (zariski P) (V k))
    (hU : ∀ᶠ k in atTop, @IsClosed _ (zariski (segreSquare P)) (U k))
    (hL : Tendsto (fun k => R.lineQuotient h σ T t n k (l k) (l' k) (U k)) atTop (𝓝 A₀)) :
    A₀ ≤ R.weightedConstant v μ (|t| * B) n := by
  apply R.line_limit hT hp hB h hr ht hc hc' hf hl _ _ hL
  · filter_upwards [hf,hV] with k hk hVk
    exact closed_surface_degrees D H hs hr hk.flag hVk v _ _ _ _
  · filter_upwards [hf,hl,hU] with k hk hk' hUk
    exact closed_square_proper H (R.right.op n) (R.weights n) hr hk.flag hk'.flag hUk

end SchemeBridge
end
