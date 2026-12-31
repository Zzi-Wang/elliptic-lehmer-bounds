import Bogomolov.MetricCurvePlace

/-! Summing the curve variation formula over a number field. The
supremum gauges for conjugate embeddings are paired, and all local
errors are counted with the normalized place weights. -/

open NumberField Set Module Filter Topology MeasureTheory
namespace Bogomolov
noncomputable section

variable {K F I X : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    [Field F] [Fintype I] [DecidableEq I] {P : X → I → F} {σ : K →+* F}
    {τ : InfinitePlace K → F →+* ℂ} (hτ : ∀ v, (τ v).comp σ = v.embedding)
    {A E : InfinitePlace K → Type*} [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    (D : ∀ v, MetricCurvePlace P (τ v) (A v) (E v))
    (C : ∀ n, SeriesChart (seriesPower P n) σ)

def metricGaugeSystem (t : ℝ) (n : ℕ) : ConjugateGauge K (Fin (powerRank P n)) :=
  metricPairedGauge (fun v => (D v).gauge (C n) t)

omit [NumberField K] in
theorem metricGaugeSystem_embedding (t : ℝ) (n : ℕ) (v : InfinitePlace K) :
    (metricGaugeSystem D C t n).gauge v.embedding = (D v).gauge (C n) t :=
  metricPairedGauge_embedding _ v

include hτ in
theorem metricGaugeSystem_baseline {B : ℝ} (hB : ∀ v, (D v).error B) (n : ℕ) :
    -(n:ℝ)*powerRank P n*B ≤ archDetShift (C n).table (metricGaugeSystem D C 0 n) :=
  metricPairedGauge_shift_lower _ _ (fun v =>
    (D v).gauge_baseline (C n) (hB v) _ (hτ v))

variable [∀ v, MeasurableSpace (E v)] [∀ v, BorelSpace (E v)]
    (hm : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus:ℝ))
    {t : ℝ} (hn : ∀ v, (D v).nonneg t)

omit [IsTotallyComplex K] in
theorem metricGaugeSystem_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → ∀ v, (D v).nonneg t := by
  choose r hr hr' using fun v => (D v).nonneg_small
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  exact ⟨r v,hr v,fun t ht w => hr' w t (ht.trans (hv w (Finset.mem_univ _)))⟩

include hm hn in
theorem metricGaugeSystem_change :
    Tendsto (fun n : ℕ =>
      (archDetShift (C n).table (metricGaugeSystem D C t n) -
        archDetShift (C n).table (metricGaugeSystem D C 0 n))/(n:ℝ)^2)
      atTop (𝓝 (archMean fun v => (D v).variation t)) := by
  have h := tendsto_finsetSum Finset.univ
    (fun v _ => ((D v).gauge_limit C (hn v) (hm v)).const_mul (archWeight v))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have he := metricPairedGauge_shift_change (fun v => (D v).gauge (C n) t)
    (fun v => (D v).gauge (C n) 0) (C n).table
  rw [archMean] at he
  refine Eq.trans ?_ (congrArg (· / (n:ℝ)^2) he.symm)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

include hτ hm hn in
theorem metricGaugeSystem_floor {B : ℝ} (hB : ∀ v, (D v).error B) :
    GaugeFloor C (metricGaugeSystem D C t)
      (archMean (fun v => (D v).variation t) - B * projectiveDegree P univ) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact gaugeFloor_of_change ((D v).image.dimension_eq.symm.trans (D v).dim)
    (Eventually.of_forall (metricGaugeSystem_baseline hτ D C hB))
    (metricGaugeSystem_change D C hm hn)

end
end Bogomolov
