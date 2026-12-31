import Bogomolov.MetricVariationBound

/-! Orienting adelic tests by a prescribed family of embeddings.
Each local model may use either member of a conjugate pair. -/
namespace Bogomolov
open Set NumberField Module MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {K F I J X : Type*} [Field K] [Field F] [Fintype I] [DecidableEq I]
    {τ : InfinitePlace K → F →+* ℂ} {σ : K →+* F} {P : X → I → F}

open scoped Classical in
def arithOrientGauge (v : InfinitePlace K) (u : K →+* ℂ) (N : ComplexGauge J) :=
  if v.embedding = u then N else N.conjugate

theorem arithOrientGauge_det [Fintype J] [DecidableEq J]
    (v : InfinitePlace K) (u : K →+* ℂ) (N : ComplexGauge J) :
    (arithOrientGauge v u N).logDet = N.logDet := by
  unfold arithOrientGauge
  split
  · rfl
  · exact N.conjugate_logDet

omit [DecidableEq I] in
theorem arithChartLog_place [Fintype J] [DecidableEq J]
    {v : InfinitePlace K} {u : K →+* ℂ} (h : InfinitePlace.mk u = v) (A : J → I → K) :
    archChartLog v.embedding A = archChartLog u A := by
  subst v
  rcases InfinitePlace.embedding_mk_eq u with he|he
  · rw [he]
  · rw [he,metricChartLog_conj]

variable [NumberField K] [IsTotallyComplex K]
    {A E : InfinitePlace K → Type*}
    [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    (hτ : ∀ v, InfinitePlace.mk ((τ v).comp σ) = v)
    (D : ∀ v, MetricCurvePlace P (τ v) (A v) (E v))
    (C : ∀ n, SeriesChart (seriesPower P n) σ)

def arithOrientedSystem (t : ℝ) (n : ℕ) : ConjugateGauge K (Fin (powerRank P n)) :=
  metricPairedGauge (fun v => arithOrientGauge v ((τ v).comp σ) ((D v).gauge (C n) t))

theorem arithOrientedSystem_shift (t : ℝ) (n : ℕ) :
    archDetShift (C n).table (arithOrientedSystem D C t n) =
      archDetShift (C n).table (metricGaugeSystem D C t n) := by
  have h := metricPairedGauge_shift (fun v =>
    arithOrientGauge v ((τ v).comp σ) ((D v).gauge (C n) t)) (C n).table
  simp only [arithOrientGauge_det] at h
  exact h.trans (metricPairedGauge_shift (fun v => (D v).gauge (C n) t) (C n).table).symm

include hτ in
theorem arithOrientedSystem_baseline {B : ℝ} (hB : ∀ v, (D v).error B) (n : ℕ) :
    -(n:ℝ)*powerRank P n*B ≤ archDetShift (C n).table (arithOrientedSystem D C 0 n) := by
  rw [arithOrientedSystem_shift,metricGaugeSystem]
  apply metricPairedGauge_shift_lower
  intro v
  rw [arithChartLog_place (hτ v)]
  exact (D v).gauge_baseline (C n) (hB v) _ rfl

variable [∀ v, MeasurableSpace (E v)] [∀ v, BorelSpace (E v)]

include hτ in
theorem arithOrientedSystem_floor
    (hm : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus:ℝ))
    {t B : ℝ} (hn : ∀ v, (D v).nonneg t) (hB : ∀ v, (D v).error B) :
    GaugeFloor C (arithOrientedSystem D C t)
      (archMean (fun v => (D v).variation t) - B*projectiveDegree P univ) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  apply gaugeFloor_of_change ((D v).image.dimension_eq.symm.trans (D v).dim)
    (Eventually.of_forall (arithOrientedSystem_baseline hτ D C hB))
  simp_rw [arithOrientedSystem_shift]
  exact metricGaugeSystem_change D C hm hn

end
end Bogomolov
