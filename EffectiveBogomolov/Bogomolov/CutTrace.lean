import Bogomolov.MetricMixedMoment
import Bogomolov.ProductSurface
import Bogomolov.CutOrbit

/-! The mass of the unperturbed product against the form of
a signed embedding only involves the common diagonal block. -/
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem cut_trace_blocks (D C : Module.End ℝ E) (X Y : E →L[ℝ] E) :
    LinearMap.trace ℝ (planePair E) ((pairDiagonal X Y).toLinearMap * metricBlock D C) =
      metricTraceForm D X + metricTraceForm D Y := by
  rw [metricBlocks_pair,metricBlocks_eq,metricBlocks_mul,metricBlocks_trace]
  simp only [zero_mul,zero_add,add_zero,metricTraceForm_apply]

theorem cut_integral_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (h : Integrable f μ) :
    ∫ z, (f z.1 + f z.2) / 2 ∂μ.prod μ = ∫ x, f x ∂μ := by
  rw [integral_div,integral_prod (fun z : X × X => f z.1 + f z.2) ((h.comp_fst μ).add (h.comp_snd μ))]
  simp_rw [integral_add (integrable_const _) h,integral_const,probReal_univ,one_smul]
  rw [integral_add h (integrable_const _),integral_const,probReal_univ,one_smul]
  ring

include hs in
theorem cut_projection_mean (he : GeoHermitian H.toKummerPresentation e) :
    (∫ x, (geoLiftPlane H e S x).starProjection ∂geoProb H e S) =
      (geoSample H e he hs).mean.toContinuousLinearMap := by
  obtain ⟨T,hm,hb⟩ := geoLift_frame_exists H e hs
  have hp := geoProb_ae H e hs hb
  refine Eq.trans (integral_congr_ae ?_) (mean_as_integral hm H e he hs hp)
  filter_upwards [hp] with x hx
  exact ContinuousLinearMap.ext (pairProjection_star hx.1 hx.2)

include hs in
theorem cut_square_trace (he : GeoHermitian H.toKummerPresentation e)
    (hd : dimension P S = 1) (D C : Module.End ℝ E) :
    (∫ z, geoLeviTrace H.squareModel (squareAxes H e) (S ×ˢ S) (metricBlock D C) z
        ∂metricCellMeasure H.squareModel (squareAxes H e) (S ×ˢ S)) =
      geoMass H e S^2 * LinearMap.trace ℝ E ((geoSample H e he hs).mean * D) := by
  have _ := geoProb_probability H e hs
  rw [pairCell_periodic_integral H e hs _ (geoLeviTrace_periodic _ _ _ _)]
  let X := fun z => (geoLiftPlane H e S z).starProjection
  let f := fun x => metricTraceForm D (X x)
  have hi : Integrable f (geoProb H e S) :=
    (metricTraceForm D).integrable_comp (metricPlane_integrable H e hs)
  have h : (∫ z, (f z.1 + f z.2) / 2 ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S)) =
      geoMass H e S^2 * LinearMap.trace ℝ E ((geoSample H e he hs).mean * D) := by
    rw [metricCurve_product_probability H e hs hd,cut_integral_pair hi]
    unfold f X
    rw [(metricTraceForm D).integral_comp_comm (metricPlane_integrable H e hs),
      cut_projection_mean H e hs he]
    rfl
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [pair_plane_ae H e hs] with z hz
  unfold geoLeviTrace geoProjTrace geoTrace
  rw [hz]
  exact congrArg (· / 2) (cut_trace_blocks D C (X z.1) (X z.2))

end
end Bogomolov
