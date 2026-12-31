import Bogomolov.GeoTanAreaFormula

/-! Weighted area formulas, including the equality of measures and the
Bochner integral version for a parametrized Euclidean submanifold. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem geo_preimage_measurable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {t : Set Y} (hs : MeasurableSet s)
    (hf : ContinuousOn f s) (ht : MeasurableSet t) :
    MeasurableSet (f ⁻¹' t ∩ s) := by
  have h := (continuousOn_iff_continuous_domRestrict.mp hf).measurable ht
  change MeasurableSet ((Subtype.val : s → X) ⁻¹' (f ⁻¹' t)) at h
  have he := (MeasurableEmbedding.subtypeVal hs).measurableSet_image' h
  rwa [image_preimage_eq_inter_range,Subtype.range_coe] at he

variable {W E B : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {f : W → E} {s : Set W}

theorem geo_area_measure (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    (geoArea E n).restrict (f '' s) =
      ((volume.withDensity (fun x => ENNReal.ofReal (areaFactor f x))).restrict s).map f := by
  have hc : ContinuousOn f s := continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  ext t ht
  have hm := geo_preimage_measurable hs hc ht
  rw [Measure.restrict_apply ht,Measure.map_apply_of_aemeasurable (hc.aemeasurable hs) ht,
    Measure.restrict_apply' hs,withDensity_apply _ hm,← image_preimage_inter]
  exact geo_area_formula hn hm (fun x hx => hf x hx.2) (hi.mono inter_subset_right)
    (fun x hx => hd x hx.2)

theorem geo_area_lintegral (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in f '' s, g y ∂geoArea E n =
      ∫⁻ x in s, ENNReal.ofReal (areaFactor f x) * g (f x) ∂volume := by
  have hc : ContinuousOn f s := continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  have hJ : ContinuousOn (areaFactor f) s := continuousOn_of_forall_continuousAt
    fun x hx => geo_areaFactor_continuousAt (hf x hx)
  rw [geo_area_measure hn hs hf hi hd,lintegral_map' hg.aemeasurable (hc.aemeasurable hs),
    restrict_withDensity hs]
  exact lintegral_withDensity_eq_lintegral_mul₀ (hJ.aemeasurable hs).ennreal_ofReal
    (hg.comp_aemeasurable (hc.aemeasurable hs))

theorem geo_area_integral [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) {g : E → B}
    (hg : AEStronglyMeasurable g ((geoArea E n).restrict (f '' s))) :
    ∫ y in f '' s, g y ∂geoArea E n =
      ∫ x in s, areaFactor f x • g (f x) ∂volume := by
  have hc : ContinuousOn f s := continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  have hJ : ContinuousOn (areaFactor f) s := continuousOn_of_forall_continuousAt
    fun x hx => geo_areaFactor_continuousAt (hf x hx)
  rw [geo_area_measure hn hs hf hi hd] at hg ⊢
  rw [integral_map (hc.aemeasurable hs) hg,restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul₀ (hJ.aemeasurable hs).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [areaFactor,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end
end Bogomolov
