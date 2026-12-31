import Bogomolov.MetricPlaneFactor

/-! Area of the image under an injective linear change, calculated in
any measurable orthonormal frame for the tangents. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ W]
    {n : ℕ} {f : W → E} {s : Set W}
    (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))

include hn hs hf hi hd in
theorem metricArea_ae {p : E → Prop} (hp : ∀ᵐ y ∂(geoArea E n).restrict (f '' s), p y) :
    ∀ᵐ x ∂volume.restrict s, p (f x) := by
  have hc : ContinuousOn f s := continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  have hJ : ContinuousOn (areaFactor f) s := continuousOn_of_forall_continuousAt
    fun x hx => geo_areaFactor_continuousAt (hf x hx)
  rw [geo_area_measure hn hs hf hi hd] at hp
  have ha := ae_of_ae_map (hc.aemeasurable hs) hp
  rw [restrict_withDensity hs,ae_withDensity_iff' (hJ.aemeasurable hs).ennreal_ofReal] at ha
  filter_upwards [ae_restrict_mem hs,ha] with x hx h
  exact h (ENNReal.ofReal_pos.mpr (geoJacobian_pos (hd x hx))).ne'

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

include hn hs hf hi hd in
theorem metricArea_image {L : E →L[ℝ] F} (hL : Function.Injective L)
    {T : E → κ → E} (hm : ∀ k, Measurable (fun y => T y k))
    (ho : ∀ᵐ y ∂(geoArea E n).restrict (f '' s), Orthonormal ℝ (T y))
    (hT : ∀ᵐ z ∂volume.restrict s,
      Submodule.span ℝ (range (T (f z))) = LinearMap.range (fderiv ℝ f z).toLinearMap) :
    geoArea F n (L '' (f '' s)) =
      ∫⁻ y in f '' s, ENNReal.ofReal (metricPlaneFactor L (T y)) ∂geoArea E n := by
  have ha : Measurable (fun y => ENNReal.ofReal (metricPlaneFactor L (T y))) :=
    ((metricPlaneFactor_continuous L).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal
  have he (x) (hx : x ∈ s) : fderiv ℝ (L ∘ f) x = L.comp (fderiv ℝ f x) := by
    rw [fderiv_comp x L.differentiableAt ((hf x hx).differentiableAt one_ne_zero),L.fderiv]
  have hf' (x) (hx : x ∈ s) : ContDiffAt ℝ 1 (L ∘ f) x :=
    L.contDiff.contDiffAt.comp x (hf x hx)
  have hd' (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ (L ∘ f) x) := by
    rw [he x hx]
    exact hL.comp (hd x hx)
  rw [← image_comp,geo_area_formula hn hs hf' (hL.injOn.comp hi (mapsTo_univ _ _)) hd',
    geo_area_lintegral hn hs hf hi hd ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs,metricArea_ae hn hs hf hi hd ho,hT] with x hx h₁ h₂
  change ENNReal.ofReal (geoJacobian (fderiv ℝ (L ∘ f) x)) = _
  rw [he x hx,metricPlaneFactor_composition (hd x hx) hL h₁ h₂,
    ENNReal.ofReal_mul (geoJacobian_nonneg _)]
  rfl

end
end Bogomolov
