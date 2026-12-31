import SchemeBridge.MetricCycle
import Bogomolov.MetricVariationBound

/-! The geometric mass input in the determinant variation is the
algebraic degree. This yields actual weighted curve tests for the
adjacent pairs of the arithmetic index argument. -/

open Bogomolov Set Module MeasureTheory NumberField Filter Topology
noncomputable section
namespace SchemeBridge

variable {I J A E X F K : Type*} [Fintype I] [DecidableEq I] [Field F] [Field K]
    {P : X → I → F} {σ : K →+* F}

section
variable [AddCommGroup A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {τ : F →+* ℂ} (D : MetricCurvePlace P τ A E)

theorem metric_place_mass : geoMass D.model D.axes D.locus =
    (projectiveDegree D.coords D.locus:ℝ) :=
  metric_cycle_real_degree D.model D.lift D.represents D.axes D.inner D.proper.closed D.proper.integral

theorem metric_place_variation (C : ∀ n, SeriesChart (seriesPower P n) σ)
    {t : ℝ} (ht : D.nonneg t) :
    Tendsto (fun n => ((D.gauge (C n) t).logDet - (D.gauge (C n) 0).logDet)/(n:ℝ)^2)
      atTop (𝓝 (D.variation t)) :=
  D.gauge_limit C ht (metric_place_mass D)

end

variable [NumberField K] [IsTotallyComplex K] [Fintype J] [DecidableEq J]
    {Q : X → J → F} {τ : InfinitePlace K → F →+* ℂ}
    (hτ : ∀ v, (τ v).comp σ = v.embedding)
    {A E A' E' : InfinitePlace K → Type*}
    [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    [∀ v, AddCommGroup (A' v)] [∀ v, NormedAddCommGroup (E' v)]
    [∀ v, InnerProductSpace ℝ (E' v)] [∀ v, FiniteDimensional ℝ (E' v)]
    [∀ v, MeasurableSpace (E v)] [∀ v, BorelSpace (E v)]
    [∀ v, MeasurableSpace (E' v)] [∀ v, BorelSpace (E' v)]
    {S : Set X} {L M : SectionFamily X F}
    (D : ∀ v, MetricCurvePlace (arith_slice P S) (τ v) (A v) (E v))
    (D' : ∀ v, MetricCurvePlace (arith_slice Q S) (τ v) (A' v) (E' v))
    (C : ∀ n, SeriesChart (seriesPower (arith_slice P S) n) σ)
    (C' : ∀ n, SeriesChart (seriesPower (arith_slice Q S) n) σ)
    (U : ∀ n, SeriesChart (seriesPower (arith_slice (diagonalSeries P Q) S) n) σ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hl : sectionFamily P hp = L) (hm : sectionFamily Q hq = M)
    (h : ∀ v, (D v).Pairs (D' v)) {a b : ℝ}
    (ha : ∀ v, (D v).error a) (hb : ∀ v, (D' v).error b)

include hτ U h ha hb in
theorem metric_curve_test {t W : ℝ}
    (ht : ∀ v, (D v).nonneg t) (ht' : ∀ v, (D' v).nonneg (-t))
    (hW : ∀ v x, |(D v).test x| ≤ W) (hW' : ∀ v x, |(D' v).test x| ≤ W) :
    let α := archMean (fun v => (D v).variation t)
    let β := archMean (fun v => (D' v).variation (-t))
    |α| ≤ L.degree S * (|t| * W) ∧ |β| ≤ M.degree S * (|t| * W) ∧
      (metricLocalGaugeTest D D' C C' hp hq hl hm t).estimates α β (2*(a+b)) := by
  refine ⟨metricGaugeSystem_bound hp hl D (fun v => metric_place_mass _) ht hW,?_,
    metricLocalGauge_estimates hτ D D' C C' U hp hq hl hm h ha hb
      (fun v => metric_place_mass _) (fun v => metric_place_mass _) ht ht'⟩
  simpa only [abs_neg] using metricGaugeSystem_bound hq hm D'
    (fun v => metric_place_mass _) ht' hW'

end SchemeBridge
end

