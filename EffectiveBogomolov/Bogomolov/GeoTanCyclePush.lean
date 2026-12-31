import Bogomolov.GeoTanRowAverage
import Bogomolov.GeoTanJacobianPush

/-! Integer density of the signed projection of a Borel piece of a
complex cycle. Oriented area in local coordinates is the signed
Jacobian of the projected parametrization. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (C : GeoLiftPatch D e S) {s : Set (GeoParam (dimension P S))}

theorem GeoLiftPatch.integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hm : MeasurableSet s) (hs : s ⊆ C.window) {g : E → F}
    (hi : IntegrableOn g (C.param '' s) (geoCycleMeasure D e S)) :
    IntegrableOn (fun z => areaFactor C.param z • g (C.param z)) s := by
  have hc : ContinuousOn C.param s :=
    continuousOn_of_forall_continuousAt fun _ hz => (C.smooth (hs hz)).continuousAt
  have hJ : ContinuousOn (areaFactor C.param) s := continuousOn_of_forall_continuousAt
    fun _ hz => geo_areaFactor_continuousAt (C.smooth (hs hz)).contDiffAt
  rw [IntegrableOn,C.measure hm hs] at hi
  have h := (integrable_withDensity_iff_integrable_smul₀' (hJ.aemeasurable hm).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
    (hi.comp_aemeasurable ((hc.aemeasurable hm).mono_ac (withDensity_absolutelyContinuous _ _)))
  simpa only [IntegrableOn,areaFactor,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Function.comp_apply] using h

variable (O : GeoOrientation D e S) (L : GeoRows (GeoPair (dimension P S)) E)
    (a : GeoParam (dimension P S))

theorem GeoOrientation.patch_push (hs : IntegralProper P S) (hm : MeasurableSet s)
    (hw : s ⊆ C.window) (hi : IntegrableOn (O.jac L) (C.param '' s) (geoCycleMeasure D e S)) :
    GeoSignedPush ((geoCycleMeasure D e S).restrict (C.param '' s)) volume (O.jac L)
      (fun x => a + geoRowsMap L x) := by
  let q := fun z => a + geoRowsMap L (C.param z)
  let w := fun z => areaFactor C.param z • O.jac L (C.param z)
  have hq (z) (hz : z ∈ s) : AnalyticAt ℝ q z := analyticAt_const.fun_add
    (((geoRowsMap L).analyticAt _).comp (C.smooth (hw hz)))
  have he : geoSignedDet q =ᵐ[volume.restrict s] w := by
    filter_upwards [C.oriented O hs hm hw,ae_restrict_mem hm] with z h hz
    have hd : HasFDerivAt q ((geoRowsMap L).comp (fderiv ℝ C.param z)) z :=
      ((geoRowsMap L).hasFDerivAt.comp z
        (C.smooth (hw hz)).differentiableAt.hasFDerivAt).const_add a
    rw [geoSignedDet,hd.fderiv,ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,
      geoRowsMap_det]
    exact (h L).symm
  have hw' : IntegrableOn w s := C.integrable hm hw hi
  have hp := (geo_signed_push volume hm hq (hw'.congr he.symm)).congr he
  have hj := (O.jac_measurable L).aestronglyMeasurable (μ := geoCycleMeasure D e S)
  refine GeoIntegerDensity.congr hp ?_ (fun f hf _ => ?_)
  · rw [C.integral hm hw hj.norm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ‖areaFactor C.param z • O.jac L (C.param z)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ areaFactor C.param z from
      Real.sqrt_nonneg _)]
    rfl
  · have hm' : Measurable (fun x => O.jac L x * f (a + geoRowsMap L x)) :=
      (O.jac_measurable L).mul (hf.measurable.comp (measurable_const.add
        (geoRowsMap L).continuous.measurable))
    rw [C.integral hm hw hm'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)

theorem GeoOrientation.cycle_push (hs : IntegralProper P S) :
    GeoSignedPush ((geoCycleMeasure D e S).restrict (geoCell D e)) volume (O.jac L)
      (fun x => a + geoRowsMap L x) := by
  let R := geoPeriodicLift D e (geoRegularOpen P S)
  let B := geoCell D e ∩ R
  have hm : MeasurableSet B := (geoCell_measurable D e).inter (geo_regular_measurable D e hs)
  have hsub : B ⊆ geoPeriodicLift D e (geoRegular P S) :=
    inter_subset_right.trans (preimage_mono (geoRegularOpen_subset P S))
  obtain ⟨K⟩ := geo_dissection D e hs hm hsub
  have hB : (geoCycleMeasure D e S).restrict (geoCell D e) =
      (geoCycleMeasure D e S).restrict B := by
    have he : ∀ᵐ x ∂geoCycleMeasure D e S, x ∈ R := geoCycle_regular_ae D e hs
    exact (Measure.restrict_restrict' (geo_regular_measurable D e hs) (s := geoCell D e)
      (μ := geoCycleMeasure D e S)) ▸ by rw [Measure.restrict_eq_self_of_ae_mem he]
  rw [hB,← K.cover]
  have hi := O.integrable L hs
  refine GeoSignedPush.iUnion K.imageMeasurable K.disjoint
    (hi.mono_set (K.cover.subset.trans inter_subset_left))
    (measurable_const.add (geoRowsMap L).continuous.measurable).aemeasurable ?_
  intro n
  exact O.patch_push (K.chart n) L a hs (K.measurable n) (K.withinChart n)
    (hi.mono_set ((mapsTo_iff_image_subset.mp (K.mapsTo n)).trans inter_subset_left))

end
end Bogomolov