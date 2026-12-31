import Bogomolov.MetricTransportLaplacian

/-! The Dirichlet term is independent of the polarization on a
projective curve, including curves with singularities. -/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I J A E Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)

include hF hp in
theorem metricLaplacian_periodic (S : Set A) :
    ∀ g ∈ geoPeriods H e, ∀ x, geoTangentialDiv H e S (∇ F) (g+x) =
      geoTangentialDiv H e S (∇ F) x := by
  have hv : ∀ g ∈ geoPeriods H e, ∀ x, ∇ F (g+x) = ∇ F x := fun g hg x =>
    congrArg (InnerProductSpace.toDual ℝ E).symm
      (geo_fderiv_periodic (hF.differentiable (by simp)) hp g hg x)
  intro g hg x
  change geoUniform H e g = 0 at hg
  rw [geoTangentialDiv,geoTangentialDiv,
    geo_fderiv_periodic ((geoGradient_smooth hF).differentiable one_ne_zero) hv g hg x,
    geoLiftPlane,geoLiftPlane,map_add,hg,zero_add]

variable {H} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace E] [BorelSpace E] (D : MetricPresentation H J Z)
    (he : GeoHermitian H.toKummerPresentation e)
    {S : Set A} (hs : IntegralProper P S) (hd : dimension P S = 1)

include hs in
theorem MetricPresentation.regular_ae :
    ∀ᵐ x ∂metricCellMeasure H e S, geoUniform H e x ∈ geoRegular D.coords S := by
  let B := geoBad D.coords S
  have hc : @IsClosed _ (zariski P) B := by rw [← D.topology]; exact geoBad_closed _ _
  have ht := geoBad_strict D.model.closed D.model.nonzero (D.proper hs).closed (D.proper hs).integral
  have hn : ∀ᵐ x ∂geoCycleMeasure H e S, geoUniform H e x ∉ B := by
    rw [ae_iff]
    simp only [not_not]
    change (geoArea E (2*dimension P S)).restrict _ (geoPeriodicLift H e B) = 0
    rw [Measure.restrict_apply (geoPeriodicLift_closed H e hc).measurableSet]
    exact measure_mono_null inter_subset_left (by
      rw [geoArea_apply,geo_proper_subset_null H e hs hc ht (by linarith),mul_zero])
  filter_upwards [metricCellMeasure_mem H e hs,ae_restrict_of_ae hn] with x hx hx'
  exact geoRegularOpen_subset _ _ ⟨hx.2,hx'⟩

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

include hs hd he hF hp in
theorem MetricPresentation.energy :
    metricCurveWeightEnergy D.model D.axes S (F ∘ (D.change e).symm) =
      metricCurveWeightEnergy H e S F := by
  let F' := F ∘ (D.change e).symm
  have h₁ := D.pull_periodic e hp
  have h₂ := metricLaplacian_periodic D.model D.axes (hF.comp (D.change e).symm.contDiff) h₁ S
  have hf : ∀ g ∈ geoPeriods D.model D.axes, ∀ y,
      F' (g+y) * (geoTangentialDiv D.model D.axes S (∇ F') (g+y) / (2*Real.pi)) =
      F' y * (geoTangentialDiv D.model D.axes S (∇ F') y / (2*Real.pi)) := by
    intro g hg y
    unfold F'
    rw [h₁ g hg y,h₂ g hg y]
  rw [metricCurveWeightEnergy,metricCurveWeightEnergy,D.integral e hs
    (f := fun y => F' y * (geoTangentialDiv D.model D.axes S (∇ F') y / (2*Real.pi))) hf]
  apply integral_congr_ae
  filter_upwards [metricCellMeasure_regular H e hs,D.regular_ae e hs] with x hx hx'
  have h := D.laplacian e he hs hd hx hF hx'
  unfold F'
  rw [Function.comp_apply,(D.change e).symm_apply_apply,← h]
  ring

include hs hF hp in
theorem MetricPresentation.integrable_test :
    Integrable (fun x => D.dilation e S x * F x) (metricCellMeasure H e S) := by
  have hi := D.integrable e hs (D.pull_periodic e hp)
    (metricCellMeasure_integrable D.model D.axes (D.proper hs)
      (hF.continuous.comp (D.change e).symm.continuous))
  simpa only [Function.comp_apply,(D.change e).symm_apply_apply] using hi

include hs hd he hF hp in
theorem MetricPresentation.variation (t : ℝ) :
    metricCurveVariation D.model D.axes S (F ∘ (D.change e).symm) t =
      t * (∫ x, D.dilation e S x * F x ∂metricCellMeasure H e S) +
      t^2/2 * metricCurveWeightEnergy H e S F := by
  rw [metricCurveVariation,D.energy e hF hp he hs hd,D.integral e hs (D.pull_periodic e hp)]
  simp only [Function.comp_apply,(D.change e).symm_apply_apply]

end
end Bogomolov
