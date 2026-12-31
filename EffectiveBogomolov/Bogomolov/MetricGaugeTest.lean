import Bogomolov.MetricCurvePair
import Bogomolov.ArithLocalGaugeTest

/-! Complex sup gauges for the curve arithmetic index theorem. The
two factors are tested with opposite weights on the same geometric
curve. The local error is retained explicitly. -/

open Set Filter Topology Module MeasureTheory NumberField
namespace Bogomolov
noncomputable section

variable {K F I J X : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : X → I → F} {Q : X → J → F} {σ : K →+* F}
    {τ : InfinitePlace K → F →+* ℂ} (hτ : ∀ v, (τ v).comp σ = v.embedding)
    {A E A' E' : InfinitePlace K → Type*}
    [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    [∀ v, AddCommGroup (A' v)] [∀ v, NormedAddCommGroup (E' v)]
    [∀ v, InnerProductSpace ℝ (E' v)] [∀ v, FiniteDimensional ℝ (E' v)]

include hτ in
omit [NumberField K] in
theorem metricGaugeSystem_product
    (D : ∀ v, MetricCurvePlace P (τ v) (A v) (E v))
    (D' : ∀ v, MetricCurvePlace Q (τ v) (A' v) (E' v))
    (C : ∀ n, SeriesChart (seriesPower P n) σ)
    (C' : ∀ n, SeriesChart (seriesPower Q n) σ)
    (U : ∀ n, SeriesChart (seriesPower (diagonalSeries P Q) n) σ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (h : ∀ v, (D v).Pairs (D' v)) {a b : ℝ}
    (ha : ∀ v, (D v).error a) (hb : ∀ v, (D' v).error b) (t : ℝ) (n : ℕ) :
    GaugeProduct (C n) (C' n) (metricGaugeSystem D C t n)
      (metricGaugeSystem D' C' (-t) n) (a+b) := by
  apply metricGaugeProduct_places (C n) (C' n)
    (fun v => (D v).gauge (C n) t) (fun v => (D' v).gauge (C' n) (-t))
  intro v υ hυ x y r s hx hy
  rw [← hτ v] at hx hy
  exact (D v).product (D' v) U (hυ.trans (hτ v).symm) (C n) (C' n) hp hq (h v)
    (ha v) (hb v) t x y r s hx hy

variable [∀ v, MeasurableSpace (E v)] [∀ v, BorelSpace (E v)]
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
    (hD : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus:ℝ))
    (hD' : ∀ v, geoMass (D' v).model (D' v).axes (D' v).locus =
      (projectiveDegree (D' v).coords (D' v).locus:ℝ))

def metricLocalGaugeTest (hl : sectionFamily P hp = L) (hm : sectionFamily Q hq = M) (t : ℝ) :
    LocalGaugeTest S L M where
  K := K
  σ := σ
  I := I
  J := J
  left := P
  right := Q
  left_ne := hp
  right_ne := hq
  left_eq := hl
  right_eq := hm
  chart := C
  chart' := C'
  gauge := metricGaugeSystem D C t
  gauge' := metricGaugeSystem D' C' (-t)

include hτ U h ha hb hD hD' in
theorem metricLocalGauge_estimates {t : ℝ}
    (ht : ∀ v, (D v).nonneg t) (ht' : ∀ v, (D' v).nonneg (-t)) :
    (metricLocalGaugeTest D D' C C' hp hq hl hm t).estimates
      (archMean fun v => (D v).variation t) (archMean fun v => (D' v).variation (-t))
      (2*(a+b)) := by
  have h₁ := metricGaugeSystem_floor hτ D C hD ht ha
  have h₂ := metricGaugeSystem_floor hτ D' C' hD' ht' hb
  have hd₁ : projectiveDegree (arith_slice P S) univ = L.degree S := by
    rw [slice_degree,← hl,sectionFamily_degree]
  have hd₂ : projectiveDegree (arith_slice Q S) univ = M.degree S := by
    rw [slice_degree,← hm,sectionFamily_degree]
  rw [hd₁] at h₁
  rw [hd₂] at h₂
  exact ⟨a,b,a+b,by linarith,h₁,h₂,Eventually.of_forall
    (metricGaugeSystem_product hτ D D' C C' U (fun x => hp x) (fun x => hq x) h ha hb t)⟩

end
end Bogomolov
