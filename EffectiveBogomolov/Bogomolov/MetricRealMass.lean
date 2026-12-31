import Bogomolov.MetricCyclePatch

/-! Change from complex orthonormal coordinates to arbitrary real
orthonormal coordinates for the canonical metric. Both the cycle measure
and the choice of a fundamental domain are accounted for. -/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m g : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (r : polarizationSpace H ≃ₗ[ℝ] E) (t : polarizationSpace H ≃ₗ[ℝ] F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem metricCycleMeasure_preserving (h : Isometry (r.symm.trans t)) (S : Set A) :
    MeasurePreserving (r.symm.trans t) (geoCycleMeasure H r S) (geoCycleMeasure H t S) := by
  let L := r.symm.trans t
  have hl (x : E) : geoUniform H t (L x) = geoUniform H r x := by
    change geoExp H (t.symm (t (r.symm x))) = _
    rw [t.symm_apply_apply]
    rfl
  have ht : geoPeriodicLift H r S = L ⁻¹' geoPeriodicLift H t S := by
    ext x
    change geoUniform H r x ∈ S ↔ geoUniform H t (L x) ∈ S
    rw [hl]
  have hm : Measurable L := h.continuous.measurable
  refine ⟨hm,?_⟩
  ext U hU
  rw [Measure.map_apply hm hU,geoCycleMeasure,Measure.restrict_apply (hm hU),ht,
    ← preimage_inter,geoCycleMeasure,Measure.restrict_apply hU]
  conv_lhs => rw [← geoArea_isometry _ h,Set.image_preimage_eq _ L.surjective]

theorem metricCycleMeasure_cell (h : Isometry (r.symm.trans t)) (S : Set A) :
    geoCycleMeasure H t S (geoCell H t) = geoCycleMeasure H r S (geoCell H r) := by
  let L := r.symm.trans t
  let b := geoPeriodBasis H r
  have hl (x : E) : L x ∈ geoPeriods H t ↔ x ∈ geoPeriods H r := by
    change geoExp H (t.symm (t (r.symm x))) = 0 ↔ _
    rw [t.symm_apply_apply]
    rfl
  have hd : geoPeriods H t = (Submodule.span ℤ (range (b.map L))).toAddSubgroup := by
    rw [← ZSpan.map]
    ext y
    refine ⟨fun hy => ?_,?_⟩
    · have h' := (hl (L.symm y)).mp (by rwa [L.apply_symm_apply])
      rw [geoPeriodBasis_span] at h'
      exact ⟨_,h',L.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      apply (hl x).mpr
      rw [geoPeriodBasis_span]
      exact hx
  have hμ : MeasurePreserving L (geoCycleMeasure H r S) (geoCycleMeasure H t S) :=
    metricCycleMeasure_preserving H r t h S
  have : Countable (geoPeriods H t) := geoPeriods_countable H t
  have _ := geoCycle_periodic H t S
  have hf := (geoCycle_cell H t S).measure_eq (geo_period_domain hd _)
  rw [hf,← hμ.measure_preimage (ZSpan.fundamentalDomain_measurableSet (b.map L)).nullMeasurableSet,
    ← ZSpan.map_fundamentalDomain,Set.preimage_image_eq _ L.injective]
  rfl

theorem metricCycleMass_eq (h : Isometry (r.symm.trans t)) (S : Set A) :
    geoMass H t S = geoMass H r S := by
  rw [geoMass,geoMass,Measure.real_def,Measure.real_def,metricCycleMeasure_cell H r t h]

variable (e : polarizationSpace H ≃ₗ[ℂ] GeoParam g)
    (hr : ∀ u v, inner ℝ (r u) (r v) = canonicalLevi H Q u v)
    (he : ∀ u v, inner ℂ (e u) (e v) = metricHermitian H Q u v)

include hr he in
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metricRealComplex_isometry : Isometry (r.symm.trans (e.restrictScalars ℝ)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have h := congrArg Complex.re (he (r.symm x) (r.symm x))
  rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖e (r.symm x)‖:ℂ)^2).re = canonicalLevi H Q (r.symm x) (r.symm x) at h
  rw [← Complex.ofReal_pow,Complex.ofReal_re,
    ← hr,r.apply_symm_apply,real_inner_self_eq_norm_sq] at h
  change ‖e (r.symm x)‖ = ‖x‖
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

include hr he in
theorem metricCycleMass_complex (S : Set A) :
    geoMass H r S = geoMass H (e.restrictScalars ℝ) S :=
  (metricCycleMass_eq H r _ (metricRealComplex_isometry H Q r e hr he) S).symm

end
end Bogomolov
