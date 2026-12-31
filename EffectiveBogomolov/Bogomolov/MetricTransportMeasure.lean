import Bogomolov.MetricNodePresentation
import Bogomolov.MetricMassRatio

/-! The density of a changed polarization on each Borel subset of
the fundamental domain. This form permits nonconstant test functions. -/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I J A E Z κ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂metricCellMeasure H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂metricCellMeasure H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

include hs hm ho hT in
theorem metricBorel_image (L : E ≃L[ℝ] Z) {B : Set E} (hb : MeasurableSet B)
    (hB : B ⊆ geoCell H e) :
    geoArea Z (2*dimension P S) (L '' (B ∩ geoPeriodicLift H e S)) =
      ∫⁻ x in B, ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (T x))
        ∂geoCycleMeasure H e S := by
  let C := B ∩ geoPeriodicLift H e (geoRegularOpen P S)
  have hr : C ⊆ geoPeriodicLift H e (geoRegular P S) :=
    inter_subset_right.trans (preimage_mono (geoRegularOpen_subset P S))
  have hc : MeasurableSet C := hb.inter
    ((geoPeriodicLift_closed H e hs.closed).measurableSet.diff
      (geoPeriodicLift_closed H e (geoBad_closed P S)).measurableSet)
  obtain ⟨K⟩ := geo_dissection H e hs hc hr
  have ho' := ae_restrict_of_ae_restrict_of_subset hB ho
  have hT' := ae_restrict_of_ae_restrict_of_subset hB hT
  rw [metricCycleImage_regular H e hs L]
  rw [geoCycle_regular_measure H e hs,Measure.restrict_restrict hb] at ho' hT' ⊢
  exact metricDissection_image K hs hr hm ho' hT' L

variable {H} (D : MetricPresentation H J Z)

include hs hm ho hT in
theorem MetricPresentation.area :
    (geoCycleMeasure D.model D.axes S).restrict (D.change e '' geoCell H e) =
      ((metricCellMeasure H e S).withDensity
        (fun x => ENNReal.ofReal (metricPlaneFactor (D.change e).toContinuousLinearMap (T x)))).map
        (D.change e) := by
  let L := D.change e
  ext B hb
  have h : geoPeriodicLift H e S = L ⁻¹' geoPeriodicLift D.model D.axes S := by
    ext x
    change geoUniform H e x ∈ S ↔ geoUniform D.model D.axes (D.change e x) ∈ S
    rw [D.uniform]
  have hmL : Measurable L := L.continuous.measurable
  have hm' : MeasurableSet (D.change e '' geoCell H e) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image' (geoCell_measurable H e)
  have hc := (hmL hb).inter (geoCell_measurable H e)
  rw [Measure.restrict_apply hb,Measure.map_apply hmL hb,withDensity_apply _ (hmL hb),
    metricCellMeasure,Measure.restrict_restrict (hmL hb),
    ← metricBorel_image H e hs hm ho hT L hc inter_subset_right,h,Set.image_inter_preimage,
    Set.image_preimage_inter,geoCycleMeasure,Measure.restrict_apply (hb.inter hm'),
    D.dimension_eq hs.integral]

def metricAreaScale (L : E ≃L[ℝ] Z) (V : Submodule ℝ E) :=
  geoJacobian (L.toContinuousLinearMap.comp V.subtypeL)

def MetricPresentation.dilation (S : Set A) (x : E) :=
  metricAreaScale (D.change e) (geoLiftPlane H e S x)

include hs in
theorem MetricPresentation.integral {f : Z → ℝ}
    (hp : ∀ g ∈ geoPeriods D.model D.axes, ∀ y, f (g+y) = f y) :
    (∫ y, f y ∂metricCellMeasure D.model D.axes S) =
      ∫ x, D.dilation e S x * f (D.change e x) ∂metricCellMeasure H e S := by
  have : Countable (geoPeriods D.model D.axes) := geoPeriods_countable _ _
  have _ := geoCycle_periodic D.model D.axes S
  have hu := metricChange_domain H D.model e D.axes (D.change e) (D.change_period e)
    (geoCycleMeasure D.model D.axes S)
  obtain ⟨T,hm,ht⟩ := geoLift_frame_exists H e hs
  have ho := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.1)
  have hT := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.2)
  have hm' : Measurable (fun x => ENNReal.ofReal
      (metricPlaneFactor (D.change e).toContinuousLinearMap (T x))) :=
    ((metricPlaneFactor_continuous _).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal
  have hmL : MeasurableEmbedding (D.change e) := (D.change e).toHomeomorph.measurableEmbedding
  rw [metricCellMeasure,(geoCycle_cell D.model D.axes S).setIntegral_eq hu
    (f := f) (fun g => hp _ g.prop),D.area e hs hm ho hT,
    hmL.integral_map,
    integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ho,hT] with x hx hx'
  rw [ENNReal.toReal_ofReal (metricPlaneFactor_nonneg _ _),smul_eq_mul,
    metricPlaneFactor_span _ hx hx']
  rfl

include hs in
theorem MetricPresentation.integrable {f : Z → ℝ}
    (hp : ∀ g ∈ geoPeriods D.model D.axes, ∀ y, f (g+y) = f y)
    (hi : Integrable f (metricCellMeasure D.model D.axes S)) :
    Integrable (fun x => D.dilation e S x * f (D.change e x)) (metricCellMeasure H e S) := by
  have : Countable (geoPeriods D.model D.axes) := geoPeriods_countable _ _
  have _ := geoCycle_periodic D.model D.axes S
  have hu := metricChange_domain H D.model e D.axes (D.change e) (D.change_period e)
    (geoCycleMeasure D.model D.axes S)
  obtain ⟨T,hm,ht⟩ := geoLift_frame_exists H e hs
  have ho := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.1)
  have hT := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.2)
  have hm' : Measurable (fun x => ENNReal.ofReal
      (metricPlaneFactor (D.change e).toContinuousLinearMap (T x))) :=
    ((metricPlaneFactor_continuous _).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal
  have hmL : MeasurableEmbedding (D.change e) := (D.change e).toHomeomorph.measurableEmbedding
  change IntegrableOn f (geoCell D.model D.axes) (geoCycleMeasure D.model D.axes S) at hi
  rw [(geoCycle_cell D.model D.axes S).integrableOn_iff hu
    (f := f) (fun g => hp _ g.prop),IntegrableOn,D.area e hs hm ho hT,
    hmL.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hm' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards [ho,hT] with x hx hx'
  rw [ENNReal.toReal_ofReal (metricPlaneFactor_nonneg _ _),smul_eq_mul,
    metricPlaneFactor_span _ hx hx']
  rfl

end
end Bogomolov
