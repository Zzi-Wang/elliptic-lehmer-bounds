import Bogomolov.ProductFrames

/-! Pulling almost-everywhere properties back to a product chart. -/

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

theorem pairSet_ae {p q : W → Prop} (hp : ∀ᵐ x ∂volume.restrict s, p x)
    (hq : ∀ᵐ y ∂volume.restrict t, q y) :
    ∀ᵐ z ∂volume.restrict (pairSet s t), p z.ofLp.1 ∧ q z.ofLp.2 := by
  have h : ∀ᵐ z ∂(volume.restrict s).prod (volume.restrict t), p z.1 ∧ q z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hq)
  rw [Measure.prod_restrict] at h
  exact ((WithLp.volume_preserving_ofLp W W).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (W × W)).symm.measurableEmbedding (s ×ˢ t)).quasiMeasurePreserving.ae h

variable [Fintype κ] [DecidableEq κ]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))

include hn hs hf hi hd in
theorem product_image_weight (L : E ≃L[ℝ] F)
    {T : E → κ → E} (hm : ∀ i, Measurable (fun y => T y i))
    (hT : ∀ᵐ z ∂volume.restrict s, Orthonormal ℝ (T (f z)) ∧
      Submodule.span ℝ (range (T (f z))) = LinearMap.range (fderiv ℝ f z).toLinearMap)
    {w : F → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in L '' (f '' s), w z ∂geoArea F n =
      ∫⁻ y in f '' s, ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (T y)) * w (L y)
        ∂geoArea E n := by
  let M := L.toContinuousLinearMap
  have ha : Measurable (fun y => ENNReal.ofReal (metricPlaneFactor M (T y)) * w (L y)) :=
    ((metricPlaneFactor_continuous M).measurable.comp (Measurable.of_eval hm)).ennreal_ofReal.mul
      (hw.comp L.continuous.measurable)
  have he (x) (hx : x ∈ s) : fderiv ℝ (L ∘ f) x = M.comp (fderiv ℝ f x) := by
    rw [fderiv_comp x L.differentiableAt ((hf x hx).differentiableAt one_ne_zero),L.hasFDerivAt.fderiv]
  have hf' (x) (hx : x ∈ s) : ContDiffAt ℝ 1 (L ∘ f) x :=
    L.contDiff.contDiffAt.comp x (hf x hx)
  have hd' (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ (L ∘ f) x) := by
    rw [he x hx]
    exact L.injective.comp (hd x hx)
  rw [← image_comp,geo_area_lintegral hn hs hf' (L.injective.injOn.comp hi (mapsTo_univ _ _))
    hd' hw,geo_area_lintegral hn hs hf hi hd ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs,hT] with x hx ht
  change ENNReal.ofReal (geoJacobian (fderiv ℝ (L ∘ f) x)) * w ((L ∘ f) x) = _
  rw [he x hx,metricPlaneFactor_composition (hd x hx) (L := M) L.injective ht.1 ht.2,
    ENNReal.ofReal_mul (geoJacobian_nonneg _),mul_assoc]
  rfl

end
end Bogomolov
