import Bogomolov.ProductImage
import Bogomolov.ProductIntegral

/-! Weighted area of a product patch after a linear change of coordinates. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

variable [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [Fintype κ] [DecidableEq κ]
    {s t : Set W} {n : ℕ} {f g : W → E}
    {T : E → κ → E} (hm : ∀ i, Measurable (fun y => T y i))

def framePair (T : E → κ → E) (z : planePair E) :=
  blockFrame (T z.ofLp.1) (T z.ofLp.2)

def pairWeight (L : planePair E ≃L[ℝ] F) (T : E → κ → E) (w : F → ℝ≥0∞)
    (z : planePair E) :=
  ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (framePair T z)) * w (L z)

include hm in
omit [FiniteDimensional ℝ F] in
theorem pairWeight_measurable (L : planePair E ≃L[ℝ] F) {w : F → ℝ≥0∞} (hw : Measurable w) :
    Measurable (pairWeight L T w) :=
  ((metricPlaneFactor_continuous L.toContinuousLinearMap).measurable.comp
    (Measurable.of_eval (blockFrame_measurable hm))).ennreal_ofReal.mul
      (hw.comp L.continuous.measurable)

variable (hn : finrank ℝ W = n) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))
    (hg : ∀ x ∈ t, ContDiffAt ℝ 1 g x) (hj : InjOn g t)
    (he : ∀ x ∈ t, Function.Injective (fderiv ℝ g x))

def PatchFrame (T : E → κ → E) (f : W → E) (s : Set W) :=
  ∀ᵐ z ∂volume.restrict s, Orthonormal ℝ (T (f z)) ∧
    Submodule.span ℝ (range (T (f z))) = LinearMap.range (fderiv ℝ f z).toLinearMap

include hs ht hf hg in
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ] in
theorem pairPatch_frame (hu : PatchFrame T f s) (hv : PatchFrame T g t) :
    PatchFrame (framePair T) (pairUp f g) (pairSet s t) := by
  unfold PatchFrame at *
  filter_upwards [ae_restrict_mem (pairSet_measurable hs ht),pairSet_ae hu hv] with z hz h
  rw [pairSet_deriv (hf _ hz.1) (hg _ hz.2)]
  exact ⟨blockFrame_orthonormal h.1.1 h.2.1,blockFrame_span h.1.2 h.2.2⟩

include hn hs ht hf hi hd hg hj he hm in
theorem pairPatch_image (hu : PatchFrame T f s) (hv : PatchFrame T g t)
    (hfin : geoArea E n (g '' t) ≠ ∞)
    (L : planePair E ≃L[ℝ] F) {w : F → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in L '' pairSet (f '' s) (g '' t), w z ∂geoArea F (2*n) =
      ∫⁻ x in f '' s, ∫⁻ y in g '' t, pairWeight L T w (WithLp.toLp 2 (x,y))
        ∂geoArea E n ∂geoArea E n := by
  have hf' (z) (hz : z ∈ pairSet s t) : ContDiffAt ℝ 1 (pairUp f g) z :=
    pairSet_smooth (hf _ hz.1) (hg _ hz.2)
  have h := product_image_weight (W := planePair W) (E := planePair E)
    (f := pairUp f g) (s := pairSet s t) (T := framePair T)
    (pairSet_dim hn) (pairSet_measurable hs ht) hf' (pairSet_injective hi hj)
    (pairSet_immersion hf hd hg he) L (blockFrame_measurable hm)
    (pairPatch_frame hs ht hf hg hu hv) hw
  rw [pairSet_image] at h
  exact h.trans (pairSet_chart_integral hn hs ht hf hi hd hg hj he hfin
    (pairWeight_measurable hm L hw))

end
end Bogomolov
