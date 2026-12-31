import Bogomolov.GeoTanUniformization

/-! Uniformization in real Euclidean coordinates, with a concrete
fundamental cell and the full periodic lift of any closed subvariety.
Any real frame is allowed, including a frame orthonormal for a chosen
polarization. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)

def geoUniform : E →+ A :=
  (geoExp D).comp e.symm.toLinearMap.toAddMonoidHom

theorem geoUniform_apply (x : E) : geoUniform D e x = geoExp D (e.symm x) := rfl

theorem geoUniform_surjective : Function.Surjective (geoUniform D e) :=
  (geoExp_surjective D).comp e.symm.surjective

omit [DecidableEq I] in
include e in
theorem geoUniform_dimension : finrank ℝ E = 2 * ambientDim P :=
  e.finrank_eq.symm.trans (geoLie_real_rank D)

def geoPeriods := (geoUniform D e).ker

def geoPeriodicLift (S : Set A) := geoUniform D e ⁻¹' S

theorem geoPeriodicLift_periodic (S : Set A) (y : E) (hy : y ∈ geoPeriods D e) (x : E) :
    y+x ∈ geoPeriodicLift D e S ↔ x ∈ geoPeriodicLift D e S := by
  have h : geoUniform D e y = 0 := hy
  rw [geoPeriodicLift,mem_preimage,mem_preimage,map_add,h,zero_add]

variable [FiniteDimensional ℝ E]

theorem geoUniform_continuous :
    let _ := geoTopology D.toKummerPresentation
    Continuous (geoUniform D e) := by
  let _ := geoTopology D.toKummerPresentation
  exact (geoExp_continuous D).comp e.symm.toContinuousLinearEquiv.continuous

theorem geoUniform_covering :
    let _ := geoTopology D.toKummerPresentation
    IsCoveringMap (geoUniform D e) := by
  let _ := geoTopology D.toKummerPresentation
  exact (geoExp_covering D).comp_homeomorph e.symm.toContinuousLinearEquiv.toHomeomorph

theorem geoUniform_open :
    let _ := geoTopology D.toKummerPresentation
    IsOpenMap (geoUniform D e) := by
  let _ := geoTopology D.toKummerPresentation
  exact (geoExp_open D).comp e.symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap

theorem geoPeriods_discrete : DiscreteTopology (geoPeriods D e) := by
  have hd : IsDiscrete ((geoExp D).ker : Set (geoLie D.toKummerPresentation)) :=
    isDiscrete_iff_discreteTopology.mpr (geoExp_discrete D)
  have h := hd.preimage e.symm.toContinuousLinearEquiv.continuous.continuousOn
    e.symm.toContinuousLinearEquiv.injective
  exact isDiscrete_iff_discreteTopology.mp h

theorem geoPeriodicLift_closed {S : Set A} (hs : @IsClosed A (zariski P) S) :
    IsClosed (geoPeriodicLift D e S) := by
  let _ := geoTopology D.toKummerPresentation
  exact (geo_closed D.toKummerPresentation hs).preimage (geoUniform_continuous D e)

theorem geoPeriods_basis :
    ∃ b : Basis (Fin (2 * ambientDim P)) ℝ E,
      geoPeriods D e = (Submodule.span ℤ (range b)).toAddSubgroup := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_compact D
  exact geo_period_basis _ ((geoUniform_open D e).isQuotientMap (geoUniform_continuous D e)
    (geoUniform_surjective D e)) (geoPeriods_discrete D e) (geoUniform_dimension D e)

def geoPeriodBasis := Classical.choose (geoPeriods_basis D e)

theorem geoPeriodBasis_span :
    geoPeriods D e = (Submodule.span ℤ (range (geoPeriodBasis D e))).toAddSubgroup :=
  Classical.choose_spec (geoPeriods_basis D e)

theorem geoPeriods_countable : Countable (geoPeriods D e) := by
  rw [geoPeriodBasis_span]
  exact inferInstanceAs (Countable (Submodule.span ℤ (range (geoPeriodBasis D e))))

def geoCell := ZSpan.fundamentalDomain (geoPeriodBasis D e)

theorem geoCell_bounded : Bornology.IsBounded (geoCell D e) :=
  ZSpan.fundamentalDomain_isBounded _

variable [MeasurableSpace E] [BorelSpace E]

theorem geoCell_measurable : MeasurableSet (geoCell D e) :=
  ZSpan.fundamentalDomain_measurableSet _

theorem geoCell_fundamental (μ : Measure E) :
    IsAddFundamentalDomain (geoPeriods D e) (geoCell D e) μ :=
  geo_period_domain (geoPeriodBasis_span D e) _

theorem geoCell_volume (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < μ.real (geoCell D e) :=
  geo_period_volume (geoPeriodBasis D e) μ

end
end Bogomolov
