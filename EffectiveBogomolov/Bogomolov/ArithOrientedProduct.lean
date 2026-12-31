import Bogomolov.ArithOrientedGauge

/-! The product test for a pair over any orientation of each
archimedean place, with the conjugate coordinates treated together. -/
namespace Bogomolov
open Set NumberField Module MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {K F I J X : Type*} [Field K] [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {P : X → I → F} {Q : X → J → F}
    {τ : InfinitePlace K → F →+* ℂ} {σ : K →+* F}
    [IsTotallyComplex K]
    {A E A' E' : InfinitePlace K → Type*}
    [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    [∀ v, AddCommGroup (A' v)] [∀ v, NormedAddCommGroup (E' v)]
    [∀ v, InnerProductSpace ℝ (E' v)] [∀ v, FiniteDimensional ℝ (E' v)]
    (hτ : ∀ v, InfinitePlace.mk ((τ v).comp σ) = v)
    (D : ∀ v, MetricCurvePlace P (τ v) (A v) (E v))
    (D' : ∀ v, MetricCurvePlace Q (τ v) (A' v) (E' v))
    (C : ∀ n, SeriesChart (seriesPower P n) σ)
    (C' : ∀ n, SeriesChart (seriesPower Q n) σ)

include hτ in
theorem arithOrientedSystem_product (U : ∀ n, SeriesChart (seriesPower (diagonalSeries P Q) n) σ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (h : ∀ v, (D v).Pairs (D' v)) {a b : ℝ}
    (ha : ∀ v, (D v).error a) (hb : ∀ v, (D' v).error b) (t : ℝ) (n : ℕ) :
    GaugeProduct (C n) (C' n) (arithOrientedSystem D C t n)
      (arithOrientedSystem D' C' (-t) n) (a+b) := by
  apply metricGaugeProduct_places (C n) (C' n)
    (fun v => arithOrientGauge v ((τ v).comp σ) ((D v).gauge (C n) t))
    (fun v => arithOrientGauge v ((τ v).comp σ) ((D' v).gauge (C' n) (-t)))
  intro v υ hυ x y r s hx hy
  by_cases he : v.embedding = (τ v).comp σ
  · unfold arithOrientGauge at hx hy
    rw [ite_eq_left he,he] at hx hy
    exact (D v).product (D' v) U (hυ.trans he) (C n) (C' n)
      hp hq (h v) (ha v) (hb v) t x y r s hx hy
  · have hv : InfinitePlace.mk v.embedding = InfinitePlace.mk ((τ v).comp σ) := by
      rw [InfinitePlace.mk_embedding,hτ]
    have hv' := (InfinitePlace.mk_eq_iff.mp hv).resolve_left he
    have h₀ : (ComplexEmbedding.conjugate υ).comp σ = (τ v).comp σ :=
      (congrArg ComplexEmbedding.conjugate hυ).trans hv'
    unfold arithOrientGauge at hx hy
    rw [ite_eq_right he] at hx hy
    apply ArchBound.of_conjugate
    apply (D v).product (D' v) U h₀ (C n) (C' n) hp hq (h v) (ha v) (hb v) t x y r s
    · rw [← hv'];exact hx
    · rw [← hv'];exact hy

end
end Bogomolov
