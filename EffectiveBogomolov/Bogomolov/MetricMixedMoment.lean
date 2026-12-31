import Bogomolov.MetricMomentFubini

/-! The second cut's mixed current on the product of an actual
integral curve depends only on four moments of the original curve.
Both choices of the sign give the same value. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (hd : dimension P S = 1)

include hs hd in
theorem metricCurve_product_probability (g : E × E → ℝ) :
    (∫ z, g z ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S)) =
      geoMass H e S ^ 2 * ∫ z, g z ∂(geoProb H e S).prod (geoProb H e S) := by
  have _ := metricCellMeasure_finite H e hs
  let c := geoCycleMeasure H e S (geoCell H e)
  have hp : 0 < c.toReal :=
    ENNReal.toReal_pos (geoCycle_cell_nonzero H e hs) (geoCycle_cell_finite H e hs)
  have h : geoProb H e S = c⁻¹ • metricCellMeasure H e S := rfl
  have hm : geoMass H e S = c.toReal := by rw [geoMass,hd,Nat.factorial_one,Nat.cast_one,one_mul]; rfl
  rw [h,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,
    integral_smul_measure,smul_eq_mul,smul_eq_mul,ENNReal.toReal_inv,hm]
  field_simp

variable (he : GeoHermitian H.toKummerPresentation e) {f : E → ℝ}
    (hf : Trig (geoPeriods H e) f) (U V : Module.End ℝ E)
    (hV : ∀ x, V (geoImag H.toKummerPresentation e x) = geoImag H.toKummerPresentation e (V x))
    (σ : Bool) (W : SquareWeights) (t : ℝ)

include hs hd he hf hV in
theorem metricMixed_probability :
    (∫ z, geoMixedWeight (metricBaseBlock V σ W)
      (pairDiagonal (geoLiftPlane H e S z.1).starProjection (geoLiftPlane H e S z.2).starProjection)
      (metricMixedTest U σ W t f (WithLp.toLp 2 z)) ∂(geoProb H e S).prod (geoProb H e S)) =
      metricMomentForm H e S f U V W t := by
  have _ := geoProb_probability H e hs
  have h₀ : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  have h := metricLinePlane_ae H e he hs hd hV W
  have h₁ := metricProjection_integrable H e hs h₀.continuous
  have h₂ := metricProjection_integrable H e hs (f := fun x => f x^2) (h₀.continuous.pow 2)
  have h₃ := metricGradient_integrable H e hs h₀
  have h₄ := metricProb_integrable H e hs h₀.continuous
  have h₅ := metricLaplacian_integrable H e hs h₀
  refine Eq.trans ?_ (metricProductKernel_integral U V σ W t h₁ h₂ h₃ h₄ h₅
    (metricGradient_zero H e he hs hf))
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
  exact metricMixed_point U V σ W hx hy hf z.1 z.2 t

include hs hd he hf hV in
theorem metricMixed_moment :
    geoMixedMoment H.squareModel (squareAxes H e) (S ×ˢ S)
      (metricBaseBlock V σ W) (metricMixedTest U σ W t f) =
      geoMass H e S ^ 2 * metricMomentForm H e S f U V W t := by
  rw [pairMixedMoment H e hs _ _ (metricMixedTest_periodic U σ W t H e hf),
    metricCurve_product_probability H e hs hd,metricMixed_probability H e hs hd he hf U V hV]

end
end Bogomolov
