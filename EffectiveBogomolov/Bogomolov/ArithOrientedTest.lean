import Bogomolov.ArithOrientedProduct
import Bogomolov.ArithRawIndex

/-! One global test obtained from actual local curve models at a
choice of embeddings over the infinite places. Choosing conjugates
does not change any determinant or the final weights. -/
namespace Bogomolov
open Set Module NumberField MeasureTheory Filter Topology
noncomputable section

universe u v w
variable {K : Type w} {I : Type u} {J : Type v} {F X : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : X → I → F} {Q : X → J → F} {σ : K →+* F}
    {τ : InfinitePlace K → F →+* ℂ} (hτ : ∀ v, InfinitePlace.mk ((τ v).comp σ) = v)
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

def arithLocalGaugeTest (hl : sectionFamily P hp = L) (hm : sectionFamily Q hq = M) (t : ℝ) :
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
  gauge := arithOrientedSystem D C t
  gauge' := arithOrientedSystem D' C' (-t)

include hτ C C' U hl hm in
theorem arithLocalGauge_estimates {t a b : ℝ}
    (h : ∀ v, (D v).Pairs (D' v))
    (ha : ∀ v, (D v).error a) (hb : ∀ v, (D' v).error b)
    (ht : ∀ v, (D v).nonneg t) (ht' : ∀ v, (D' v).nonneg (-t))
    (hD : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus:ℝ))
    (hD' : ∀ v, geoMass (D' v).model (D' v).axes (D' v).locus =
      (projectiveDegree (D' v).coords (D' v).locus:ℝ)) :
    (arithLocalGaugeTest D D' C C' hp hq hl hm t).estimates
      (archMean fun v => (D v).variation t) (archMean fun v => (D' v).variation (-t))
      (2*(a+b)) := by
  have h₁ := arithOrientedSystem_floor hτ D C hD ht ha
  have h₂ := arithOrientedSystem_floor hτ D' C' hD' ht' hb
  rw [slice_degree,← sectionFamily_degree hp,hl] at h₁
  rw [slice_degree,← sectionFamily_degree hq,hm] at h₂
  exact ⟨a,b,a+b,by linarith,h₁,h₂,Eventually.of_forall
    (arithOrientedSystem_product hτ D D' C C' U (fun x => hp x) (fun x => hq x) h ha hb t)⟩

include hτ C C' U hl hm in
theorem arithLocalGauge_entry {t a b W : ℝ} {value : InfinitePlace K → ℝ}
    (h : ∀ v, (D v).Pairs (D' v))
    (ha : ∀ v, (D v).error a) (hb : ∀ v, (D' v).error b)
    (ht : ∀ v, (D v).nonneg t) (ht' : ∀ v, (D' v).nonneg (-t))
    (hW : ∀ v x, |(D v).test x| ≤ W) (hW' : ∀ v x, |(D' v).test x| ≤ W)
    (he : ∀ v, (D v).variation t + (D' v).variation (-t) = value v)
    (hD : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus:ℝ))
    (hD' : ∀ v, geoMass (D' v).model (D' v).axes (D' v).locus =
      (projectiveDegree (D' v).coords (D' v).locus:ℝ)) :
    ∃ α β : ℝ, archMean value ≤ α+β ∧ |α| ≤ L.degree S*(|t| * W) ∧
      |β| ≤ M.degree S*(|t| * W) ∧ ∃ T : LocalGaugeTest.{u,v,w} S L M, T.estimates α β (2*(a+b)) := by
  refine ⟨archMean (fun v => (D v).variation t),archMean (fun v => (D' v).variation (-t)),?_,
    metricGaugeSystem_bound hp hl D hD ht hW,?_,arithLocalGaugeTest D D' C C' hp hq hl hm t,
    arithLocalGauge_estimates hτ D D' C C' U hp hq hl hm h ha hb ht ht' hD hD'⟩
  · unfold archMean
    simp_rw [← he,mul_add,Finset.sum_add_distrib]
    exact le_rfl
  · simpa only [abs_neg] using metricGaugeSystem_bound hq hm D' hD' ht' hW'

end
end Bogomolov
