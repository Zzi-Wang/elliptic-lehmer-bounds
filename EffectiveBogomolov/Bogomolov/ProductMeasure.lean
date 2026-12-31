import Bogomolov.ProductMass
import Bogomolov.MetricCurveVolume

/-! The exact product law for the cycle measure in the product cell. -/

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairWeight_id {ι : Type*} [Fintype ι] [DecidableEq ι] {T : E → ι → E}
    {x y : E} (hx : Orthonormal ℝ (T x)) (hy : Orthonormal ℝ (T y))
    (w : planePair E → ℝ≥0∞) :
    pairWeight (ContinuousLinearEquiv.refl ℝ (planePair E)) T w (WithLp.toLp 2 (x,y)) =
      w (WithLp.toLp 2 (x,y)) := by
  change ENNReal.ofReal (Real.sqrt (gram ℝ (blockFrame (T x) (T y))).det) *
    w (WithLp.toLp 2 (x,y)) = _
  rw [gram_eq_one_iff_orthonormal.mpr (blockFrame_orthonormal hx hy),
    det_one,Real.sqrt_one,ENNReal.ofReal_one,one_mul]

include hs in
theorem pairCell_lintegral {w : planePair E → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in pairSet (geoCell H e) (geoCell H e), w z ∂
        geoCycleMeasure H.squareModel (squareAxes H e) (S ×ˢ S) =
      ∫⁻ z, w (WithLp.toLp 2 z) ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S) := by
  have _ := metricCellMeasure_finite H e hs
  obtain ⟨T,hm,hb⟩ := geoLift_frame_exists H e hs
  have ho := geoProb_ae H e hs (hb.mono fun _ h => h.1)
  have ht := geoProb_ae H e hs (hb.mono fun _ h => h.2)
  let L := ContinuousLinearEquiv.refl ℝ (planePair E)
  have h := pairCycle_image H e hs hm ho ht L hw
  dsimp only at h
  rw [show (⇑L) = id from rfl,image_id,pairSet_lift] at h
  have hme : Measurable (fun z : E × E => w (WithLp.toLp 2 z)) :=
    hw.comp (MeasurableEquiv.toLp 2 (E × E)).measurable
  rw [geoCycleMeasure,Measure.restrict_restrict
    (pairSet_measurable (geoCell_measurable H e) (geoCell_measurable H e)),
    dim_segre_square H hs,lintegral_prod _ hme.aemeasurable]
  refine h.trans ?_
  apply lintegral_congr_ae
  filter_upwards [(geoProb_ae_iff H e hs).mp ho] with x hx
  apply lintegral_congr_ae
  filter_upwards [(geoProb_ae_iff H e hs).mp ho] with y hy
  exact pairWeight_id hx hy w

include hs in
theorem pairCell_measure :
    (geoCycleMeasure H.squareModel (squareAxes H e) (S ×ˢ S)).restrict
        (pairSet (geoCell H e) (geoCell H e)) =
      ((metricCellMeasure H e S).prod (metricCellMeasure H e S)).map (WithLp.toLp 2) := by
  have hm : Measurable (@WithLp.toLp 2 (E × E)) := (MeasurableEquiv.toLp 2 (E × E)).measurable
  ext B hB
  rw [← lintegral_indicator_one hB,← lintegral_indicator_one hB,
    lintegral_map (measurable_one.indicator hB) hm]
  exact pairCell_lintegral H e hs (measurable_one.indicator hB)

end
end Bogomolov
