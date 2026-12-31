import Bogomolov.ProductPatch

/-! The normalized Hausdorff integral on a product of smooth patches. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

variable [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s t : Set W} {n : ℕ} {f g : W → E}

theorem pairSet_lintegral (s t : Set W) (w : planePair W → ℝ≥0∞) :
    ∫⁻ z in pairSet s t, w z ∂volume =
      ∫⁻ z, w (WithLp.toLp 2 z) ∂(volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.prod_restrict]
  exact ((WithLp.volume_preserving_toLp W W).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (W × W)).measurableEmbedding w (pairSet s t)).symm

variable (hn : finrank ℝ W = n) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))
    (hg : ∀ x ∈ t, ContDiffAt ℝ 1 g x) (hj : InjOn g t)
    (he : ∀ x ∈ t, Function.Injective (fderiv ℝ g x))

include hf hg hd he in
omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pairSet_immersion (z : planePair W) (hz : z ∈ pairSet s t) :
    Function.Injective (fderiv ℝ (pairUp f g) z) := by
  rw [pairSet_deriv (hf _ hz.1) (hg _ hz.2)]
  exact pairLinear_injective (hd _ hz.1) (he _ hz.2)

include hs ht hf hg in
theorem pairSet_aemeasurable {w : planePair E → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun z : W × W => ENNReal.ofReal
      (areaFactor (pairUp f g) (WithLp.toLp 2 z)) * w (pairUp f g (WithLp.toLp 2 z)))
      ((volume.restrict s).prod (volume.restrict t)) := by
  have hf' (z) (hz : z ∈ pairSet s t) : ContDiffAt ℝ 1 (pairUp f g) z :=
    pairSet_smooth (hf _ hz.1) (hg _ hz.2)
  rw [Measure.prod_restrict]
  have hc := (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm.continuous
  refine AEMeasurable.mul (AEMeasurable.ennreal_ofReal ?_) (hw.comp_aemeasurable ?_)
  · exact ContinuousOn.aemeasurable (continuousOn_of_forall_continuousAt
      fun z hz => (geo_areaFactor_continuousAt (hf' (WithLp.toLp 2 z) hz)).comp
        hc.continuousAt) (hs.prod ht)
  · exact ContinuousOn.aemeasurable (continuousOn_of_forall_continuousAt
      fun z hz => (hf' (WithLp.toLp 2 z) hz).continuousAt.comp hc.continuousAt) (hs.prod ht)

include hn hs ht hf hi hd hg hj he in
theorem pairSet_chart_integral (hfin : geoArea E n (g '' t) ≠ ∞)
    {w : planePair E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in pairSet (f '' s) (g '' t), w z ∂geoArea (planePair E) (2*n) =
      ∫⁻ x in f '' s, ∫⁻ y in g '' t, w (WithLp.toLp 2 (x,y))
        ∂geoArea E n ∂geoArea E n := by
  have _ : IsFiniteMeasure ((geoArea E n).restrict (g '' t)) :=
    ⟨by simpa using hfin.lt_top⟩
  have hm : Measurable (fun z : E × E => w (WithLp.toLp 2 z)) :=
    hw.comp (MeasurableEquiv.toLp 2 (E × E)).measurable
  have hf' (z) (hz : z ∈ pairSet s t) : ContDiffAt ℝ 1 (pairUp f g) z :=
    pairSet_smooth (hf _ hz.1) (hg _ hz.2)
  have ha := pairSet_aemeasurable hs ht hf hg hw
  rw [← pairSet_image]
  have h₁ := pairSet_dim hn
  have h₂ := pairSet_measurable hs ht
  have h₃ := pairSet_injective hi hj
  have h₄ := pairSet_immersion hf hd hg he
  have h₅ := geo_area_lintegral (W := planePair W) (E := planePair E)
    (f := pairUp f g) (n := 2*n) (s := pairSet s t) (g := w) h₁ h₂ hf' h₃ h₄ hw
  refine h₅.trans ?_
  rw [pairSet_lintegral]
  rw [lintegral_prod _ ha]
  rw [geo_area_lintegral hn hs hf hi hd (hm.lintegral_prod_right'
      (ν := (geoArea E n).restrict (g '' t)))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have hw' : Measurable (fun y : E => w (WithLp.toLp 2 (f x,y))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [geo_area_lintegral hn ht hg hj he hw',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with y hy
  have h := pairSet_deriv (z := WithLp.toLp 2 (x,y)) (hf _ hx) (hg _ hy)
  change ENNReal.ofReal (geoJacobian (fderiv ℝ (pairUp f g) (WithLp.toLp 2 (x,y)))) *
    w (pairUp f g (WithLp.toLp 2 (x,y))) = _
  rw [h,pairLinear_jacobian,ENNReal.ofReal_mul (geoJacobian_nonneg _),mul_assoc]
  rfl

end
end Bogomolov
