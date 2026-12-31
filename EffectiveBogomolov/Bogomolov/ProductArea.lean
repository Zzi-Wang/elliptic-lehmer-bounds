import Bogomolov.ProductCell
import Bogomolov.ProductCycle

/-! The normalized, unweighted area of a product after a linear change. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S)
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂geoProb H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

def pairDensity (L : planePair E ≃L[ℝ] F) (T : E → κ → E) (z : E × E) :=
  metricPlaneFactor L.toContinuousLinearMap (blockFrame (T z.1) (T z.2))

include hm in
omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem pairDensity_measurable (L : planePair E ≃L[ℝ] F) :
    Measurable (pairDensity L T) :=
  ((metricPlaneFactor_continuous L.toContinuousLinearMap).measurable.comp
    (Measurable.of_eval (blockFrame_measurable hm))).comp
    (MeasurableEquiv.toLp 2 (E × E)).measurable

include hs hm ho hT in
theorem pairCycle_area (L : planePair E ≃L[ℝ] F) :
    let B := geoCell H e ∩ geoPeriodicLift H e S
    geoArea F (2*(2*dimension P S)) (L '' pairSet B B) =
      ∫⁻ x in geoCell H e, ∫⁻ y in geoCell H e, ENNReal.ofReal (pairDensity L T (x,y))
        ∂geoCycleMeasure H e S ∂geoCycleMeasure H e S := by
  have h := pairCycle_image H e hs hm ho hT L (w := fun _ => 1) measurable_const
  dsimp only [pairWeight] at h
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at h
  exact h

include hs hm ho hT in
theorem pairCycle_area_real (L : planePair E ≃L[ℝ] F) :
    let B := geoCell H e ∩ geoPeriodicLift H e S
    (geoArea F (2*(2*dimension P S))).real (L '' pairSet B B) =
      ((geoCycleMeasure H e S).real (geoCell H e))^2 *
        ∫ z, pairDensity L T z ∂(geoProb H e S).prod (geoProb H e S) := by
  have _ := geoProb_probability H e hs
  have hpos : 0 < (geoCycleMeasure H e S (geoCell H e)).toReal :=
    ENNReal.toReal_pos (geoCycle_cell_nonzero H e hs) (geoCycle_cell_finite H e hs)
  have hmeas := pairDensity_measurable hm L
  have hnn (z) : 0 ≤ pairDensity L T z := metricPlaneFactor_nonneg _ _
  dsimp only
  rw [Measure.real_def,pairCycle_area H e hs hm ho hT L,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable,
    lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  simp only [geoProb,lintegral_smul_measure,smul_eq_mul]
  simp_rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (geoCycle_cell_nonzero H e hs))]
  rw [Measure.real_def,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  field_simp

end
end Bogomolov
