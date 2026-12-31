import Bogomolov.MetricDissectionArea

/-! The cycle area after a linear change of coordinates. The exceptional
subset lies in a proper algebraic subvariety, so its image under the
linear change is still null for the top-dimensional area measure. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (L : E ≃L[ℝ] F)

include hs in
omit [FiniteDimensional ℝ F] in
theorem metricCycleImage_regular (U : Set E) :
    geoArea F (2*dimension P S) (L '' (U ∩ geoPeriodicLift H e S)) =
      geoArea F (2*dimension P S) (L '' (U ∩ geoPeriodicLift H e (geoRegularOpen P S))) := by
  let Z := geoPeriodicLift H e (geoBad P S)
  let R := geoPeriodicLift H e (geoRegularOpen P S)
  have hZ : geoArea E (2*dimension P S) Z = 0 := by
    rw [geoArea_apply,geo_proper_subset_null H e hs (geoBad_closed P S)
      (geoBad_strict H.closed H.nonzero hs.closed hs.integral) (by linarith),mul_zero]
  have hn : geoArea F (2*dimension P S) (L '' (U ∩ Z)) = 0 := by
    apply le_antisymm _ bot_le
    refine (geoArea_lipschitz L.toContinuousLinearMap.lipschitzWith.lipschitzOnWith _).trans ?_
    rw [measure_mono_null inter_subset_right hZ,mul_zero]
    exact le_rfl
  have he : geoPeriodicLift H e S = R ∪ Z := by
    unfold R Z geoPeriodicLift
    rw [← preimage_union,geoBad_union hs.closed]
  rw [he,inter_union_distrib_left,image_union]
  apply le_antisymm ((measure_union_le _ _).trans (by rw [hn,add_zero]))
  exact measure_mono subset_union_left

variable [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂geoProb H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

include hs hm ho hT in
theorem metricCycleImage_lintegral :
    geoArea F (2*dimension P S) (L '' (geoCell H e ∩ geoPeriodicLift H e S)) =
      ∫⁻ y in geoCell H e, ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (T y))
        ∂geoCycleMeasure H e S := by
  let R := geoRegularOpen P S
  have ht : @IsClosed _ (zariski P) (S \ R) := by
    change @IsClosed _ (zariski P) (S \ (S \ geoBad P S))
    rw [sdiff_sdiff_cancel_left (geoBad_subset hs.closed)]
    exact geoBad_closed P S
  have hne : R.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset
      (geoBad_strict H.closed H.nonzero hs.closed hs.integral)
    exact ⟨x,hx,hx'⟩
  have hr : R ⊆ geoRegular P S := geoRegularOpen_subset P S
  have hm' := geoCycle_restrict_regular H e hs hr ht hne (geoCell H e)
  have ho' := (geoProb_ae_iff H e hs).mp ho
  have hT' := (geoProb_ae_iff H e hs).mp hT
  rw [hm'] at ho' hT'
  rw [metricCycleImage_regular H e hs L,hm']
  obtain ⟨C⟩ := geoCell_dissection H e hs hr ht
  exact metricDissection_image C hs (inter_subset_right.trans (preimage_mono hr)) hm ho' hT' L

include hs hm ho hT in
theorem metricCycleImage_real :
    (geoArea F (2*dimension P S)).real (L '' (geoCell H e ∩ geoPeriodicLift H e S)) =
      (geoCycleMeasure H e S).real (geoCell H e) *
        ∫ y, metricPlaneFactor L.toContinuousLinearMap (T y) ∂geoProb H e S := by
  have ha : Measurable (fun y => metricPlaneFactor L.toContinuousLinearMap (T y)) :=
    (metricPlaneFactor_continuous _).measurable.comp (Measurable.of_eval hm)
  have hpos : 0 < (geoCycleMeasure H e S).real (geoCell H e) :=
    ENNReal.toReal_pos (geoCycle_cell_nonzero H e hs) (geoCycle_cell_finite H e hs)
  rw [geoProb_integral,smul_eq_mul,mul_inv_cancel_left₀ hpos.ne',
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => metricPlaneFactor_nonneg _ _)
      ha.aestronglyMeasurable,Measure.real_def,metricCycleImage_lintegral H e hs L hm ho hT]

end
end Bogomolov
