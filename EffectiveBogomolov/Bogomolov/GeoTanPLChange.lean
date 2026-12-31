import Bogomolov.GeoTanPolarFormula
import Bogomolov.MetricTransportMeasure

/-! Linear changes of the Euclidean covering coordinates, without
changing the underlying projective presentation. -/
open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E κ : Type*} [Fintype I] [DecidableEq I] 
    [AddCommGroup A] {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (L : E ≃L[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂metricCellMeasure H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂metricCellMeasure H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem geo_change_uniform (x : E) :
    geoUniform H (e.trans L.toLinearEquiv) (L x) = geoUniform H e x := by
  change geoExp H (e.symm (L.symm (L x))) = _
  rw [L.symm_apply_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem geo_change_period (x : E) :
    L x ∈ geoPeriods H (e.trans L.toLinearEquiv) ↔ x ∈ geoPeriods H e := by
  rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,geo_change_uniform]

include hs hm ho hT in
theorem geo_change_area :
    (geoCycleMeasure H (e.trans L.toLinearEquiv) S).restrict (L '' geoCell H e) =
      ((metricCellMeasure H e S).withDensity
        (fun x => ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (T x)))).map
        L := by
  ext B hb
  have h : geoPeriodicLift H e S = L ⁻¹' geoPeriodicLift H (e.trans L.toLinearEquiv) S := by
    ext x
    change geoUniform H e x ∈ S ↔ geoUniform H (e.trans L.toLinearEquiv) (L x) ∈ S
    rw [geo_change_uniform]
  have hmL : Measurable L := L.continuous.measurable
  have hm' : MeasurableSet (L '' geoCell H e) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image' (geoCell_measurable H e)
  have hc := (hmL hb).inter (geoCell_measurable H e)
  rw [Measure.restrict_apply hb,Measure.map_apply hmL hb,withDensity_apply _ (hmL hb),
    metricCellMeasure,Measure.restrict_restrict (hmL hb),
    ← metricBorel_image H e hs hm ho hT L hc inter_subset_right,h,Set.image_inter_preimage,
    Set.image_preimage_inter,geoCycleMeasure,Measure.restrict_apply (hb.inter hm')]

include hs in
theorem geo_change_integral {f : E → ℝ}
    (hp : ∀ g ∈ geoPeriods H (e.trans L.toLinearEquiv), ∀ y, f (g+y) = f y) :
    (∫ y, f y ∂metricCellMeasure H (e.trans L.toLinearEquiv) S) =
      ∫ x, metricAreaScale L (geoLiftPlane H e S x) * f (L x) ∂metricCellMeasure H e S := by
  have : Countable (geoPeriods H (e.trans L.toLinearEquiv)) := geoPeriods_countable _ _
  have _ := geoCycle_periodic H (e.trans L.toLinearEquiv) S
  have hu := metricChange_domain H H e (e.trans L.toLinearEquiv) L (geo_change_period H e L)
    (geoCycleMeasure H (e.trans L.toLinearEquiv) S)
  obtain ⟨T,hm,ht⟩ := geoLift_frame_exists H e hs
  have ho := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.1)
  have hT := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.2)
  have hm' : Measurable (fun x => ENNReal.ofReal
      (metricPlaneFactor L.toContinuousLinearMap (T x))) :=
    ((metricPlaneFactor_continuous _).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal
  have hmL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [metricCellMeasure,(geoCycle_cell H (e.trans L.toLinearEquiv) S).setIntegral_eq hu
    (f := f) (fun g => hp _ g.prop),geo_change_area H e L hs hm ho hT,
    hmL.integral_map,
    integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ho,hT] with x hx hx'
  rw [ENNReal.toReal_ofReal (metricPlaneFactor_nonneg _ _),smul_eq_mul,
    metricPlaneFactor_span _ hx hx']
  rfl

include hs in
theorem geo_change_integrable {f : E → ℝ}
    (hp : ∀ g ∈ geoPeriods H (e.trans L.toLinearEquiv), ∀ y, f (g+y) = f y)
    (hi : Integrable f (metricCellMeasure H (e.trans L.toLinearEquiv) S)) :
    Integrable (fun x => metricAreaScale L (geoLiftPlane H e S x) * f (L x)) (metricCellMeasure H e S) := by
  have : Countable (geoPeriods H (e.trans L.toLinearEquiv)) := geoPeriods_countable _ _
  have _ := geoCycle_periodic H (e.trans L.toLinearEquiv) S
  have hu := metricChange_domain H H e (e.trans L.toLinearEquiv) L (geo_change_period H e L)
    (geoCycleMeasure H (e.trans L.toLinearEquiv) S)
  obtain ⟨T,hm,ht⟩ := geoLift_frame_exists H e hs
  have ho := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.1)
  have hT := ae_restrict_of_ae (s := geoCell H e) (ht.mono fun _ h => h.2)
  have hm' : Measurable (fun x => ENNReal.ofReal
      (metricPlaneFactor L.toContinuousLinearMap (T x))) :=
    ((metricPlaneFactor_continuous _).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal
  have hmL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  change IntegrableOn f (geoCell H (e.trans L.toLinearEquiv)) (geoCycleMeasure H (e.trans L.toLinearEquiv) S) at hi
  rw [(geoCycle_cell H (e.trans L.toLinearEquiv) S).integrableOn_iff hu
    (f := f) (fun g => hp _ g.prop),IntegrableOn,geo_change_area H e L hs hm ho hT,
    hmL.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hm' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards [ho,hT] with x hx hx'
  rw [ENNReal.toReal_ofReal (metricPlaneFactor_nonneg _ _),smul_eq_mul,
    metricPlaneFactor_span _ hx hx']
  rfl

end
end Bogomolov