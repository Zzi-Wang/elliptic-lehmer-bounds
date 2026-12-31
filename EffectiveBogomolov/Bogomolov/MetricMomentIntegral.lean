import Bogomolov.MetricMixedPoint

/-! Integrable weighted projections and tangential gradients. The
weighted gradient of a periodic function against itself has zero
mean by stationarity; this cancels both signed mixed Hessian terms. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    {f : E → ℝ}

include hs in
theorem metricProb_integrable {V : Type*} [NormedAddCommGroup V] {G : E → V} (hG : Continuous G) :
    Integrable G (geoProb H e S) :=
  (metricCellMeasure_integrable H e hs hG).smul_measure
    (ENNReal.inv_ne_top.mpr (geoCycle_cell_nonzero H e hs))

include hs in
theorem metricPlane_integrable :
    Integrable (fun x => (geoLiftPlane H e S x).starProjection) (geoProb H e S) := by
  have _ := geoProb_probability H e hs
  obtain ⟨T,hm,ht⟩ := geoLift_frame_exists H e hs
  have hp := geoProb_ae H e hs ht
  refine (pairProjection_integrable hm (hp.mono fun _ h => h.1)).congr ?_
  filter_upwards [hp] with x hx
  exact ContinuousLinearMap.ext fun v => (pairProjection_star hx.1 hx.2 v).symm

include hs in
theorem metricProjection_integrable (hf : Continuous f) :
    Integrable (fun x => f x • (geoLiftPlane H e S x).starProjection) (geoProb H e S) := by
  obtain ⟨C,_,hC⟩ := metricCellMeasure_bound H e hs hf
  exact (metricPlane_integrable H e hs).bdd_smul C hf.measurable.aestronglyMeasurable
    ((geoProb_ae_iff H e hs).mpr hC)

include hs in
theorem metricLaplacian_integrable (hf : ContDiff ℝ 2 f) :
    Integrable (fun x => f x * geoTangentialDiv H e S (∇ f) x) (geoProb H e S) := by
  have h := metricTrace_weighted H e hs ((geoGradient_smooth hf).continuous_fderiv one_ne_zero)
    hf.continuous
  exact h.smul_measure (ENNReal.inv_ne_top.mpr (geoCycle_cell_nonzero H e hs))


include hs in
theorem metricGradient_integrable (hf : ContDiff ℝ 2 f) :
    Integrable (fun x => f x • (geoLiftPlane H e S x).starProjection (∇ f x)) (geoProb H e S) := by
  have hg := (geoGradient_smooth hf).continuous
  have hp := metricPlane_integrable H e hs
  have h : Integrable (fun x => (geoLiftPlane H e S x).starProjection (∇ f x)) (geoProb H e S) :=
    (metricProb_integrable H e hs hg).norm.mono'
      ((ContinuousLinearMap.apply ℝ E).aestronglyMeasurable_comp₂
        hg.measurable.aestronglyMeasurable hp.aestronglyMeasurable)
      (ae_of_all _ fun x => Submodule.norm_starProjection_apply_le _ _)
  obtain ⟨C,_,hC⟩ := metricCellMeasure_bound H e hs hf.continuous
  exact h.bdd_smul C hf.continuous.measurable.aestronglyMeasurable
    ((geoProb_ae_iff H e hs).mpr hC)

theorem metricGradient_zero (he : GeoHermitian H.toKummerPresentation e)
    (hs : IntegralProper P S) (hf : Trig (geoPeriods H e) f) :
    (∫ x, f x • (geoLiftPlane H e S x).starProjection (∇ f x) ∂geoProb H e S) = 0 := by
  let M := geoSample H e he hs
  have hi := metricGradient_integrable H e hs (hf.smooth.of_le (by simp))
  apply ext_inner_left ℝ
  intro u
  rw [inner_zero_right,← integral_inner hi]
  refine Eq.trans ?_ (M.moment_zero u hf)
  change _ = ∫ x, M.weightedDerivative u f f x ∂geoProb H e S
  apply integral_congr_ae
  have hu : ∀ᵐ x ∂geoProb H e S, M.tangentProjection u x =
      (geoLiftPlane H e S x).starProjection u := geoSample_projection H e he hs u
  have hx : ∀ᵐ x ∂geoProb H e S, M.p x = x := geoSample_id H e he hs
  filter_upwards [hu,hx] with x hx hy
  dsimp only [TorusSample.weightedDerivative]
  rw [← M.projectedDerivative,hx,hy,real_inner_smul_right,real_inner_comm _ u,
    Submodule.inner_starProjection_left_eq_right,inner_gradient_left]
  rfl

end
end Bogomolov
