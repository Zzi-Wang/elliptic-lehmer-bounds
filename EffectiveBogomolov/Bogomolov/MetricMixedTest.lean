import Bogomolov.MetricMoment

/-! Tests for the second cut. The arithmetic target divided by the
square of the graph scale is an integral of a single tangential trace. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (t : ℝ)
    {f : E → ℝ} {Γ : AddSubgroup E}

theorem metricMixedTest_continuous (hf : Trig Γ f) :
    Continuous (metricMixedTest U σ W t f) := by
  let l := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have h₀ : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  have h₁ : ContDiff ℝ 2 (metricSquareWeight f f) :=
    (h₀.comp (contDiff_fst.comp l.contDiff)).mul (h₀.comp (contDiff_snd.comp l.contDiff))
  unfold metricMixedTest
  apply Continuous.smul h₁.continuous
  apply Continuous.add continuous_const
  exact ((geoGradient_smooth h₁).continuous_fderiv one_ne_zero).const_smul (t^2 / (2*Real.pi))

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (hf : Trig (geoPeriods H e) f)

include hf in
theorem metricMixedTest_periodic :
    ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ z,
      metricMixedTest U σ W t f (g+z) = metricMixedTest U σ W t f z := by
  let F := metricSquareWeight f f
  have hg := metricSquareWeight_trig H e hf hf
  have hF : ContDiff ℝ 2 F := hg.smooth.of_le (by simp)
  have hp : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ z, F (g+z) = F z :=
    fun _ h => hg.periodic h
  have hv : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ z, ∇ F (g+z) = ∇ F z :=
    fun g h z => congrArg (InnerProductSpace.toDual ℝ _).symm
      (geo_fderiv_periodic (hF.differentiable (by simp)) hp g h z)
  intro g h z
  dsimp only [metricMixedTest]
  unfold F at hp hv hF
  rw [hp g h z,geo_fderiv_periodic ((geoGradient_smooth hF).differentiable one_ne_zero) hv g h z]


variable [MeasurableSpace E] [BorelSpace E] {S : Set A}

theorem metricTrace_integrable (hs : IntegralProper P S) (G : E → E →L[ℝ] E)
    (hG : Continuous G) :
    Integrable (fun x => geoProjTrace (geoLiftPlane H e S x) (G x))
      (metricCellMeasure H e S) := by
  have hm : AEStronglyMeasurable (fun x => geoProjTrace (geoLiftPlane H e S x) (G x))
      (geoCycleMeasure H e S) := by
    let b := stdOrthonormalBasis ℝ E
    apply AEMeasurable.aestronglyMeasurable
    simp_rw [geoProjTrace_sum b]
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact ((geoLiftPlane_measurable H e hs (b i)).aestronglyMeasurable.inner
      (𝕜 := ℝ) (hG.clm_apply continuous_const).measurable.aestronglyMeasurable).aemeasurable
  exact ((metricCellMeasure_integrable H e hs hG).norm.const_mul (finrank ℝ E:ℝ)).mono'
    hm.restrict (ae_of_all _ fun x => geoProjTrace_bound _ _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem metricProjTrace_linear (X : Submodule ℝ E) (G L : E →L[ℝ] E) (a b c : ℝ) :
    geoProjTrace X (a • (b • G + c • L)) =
      a * (b * geoProjTrace X G + c * geoProjTrace X L) := by
  unfold geoProjTrace geoTrace
  simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.toLinearMap_add,map_smul,map_add,
    smul_eq_mul]


omit [MeasurableSpace E] [BorelSpace E] in
theorem metricProjTrace_smul (X : Submodule ℝ E) (G : E →L[ℝ] E) (a : ℝ) :
    geoProjTrace X (a • G) = a * geoProjTrace X G := by
  unfold geoProjTrace geoTrace
  simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.toLinearMap_smul,map_smul,
    smul_eq_mul]

theorem metricTrace_weighted (hs : IntegralProper P S) {G : E → E →L[ℝ] E}
    (hG : Continuous G) {g : E → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * geoProjTrace (geoLiftPlane H e S x) (G x))
      (metricCellMeasure H e S) := by
  have ht := metricTrace_integrable H e hs (fun x => g x • G x) (hg.smul hG)
  simpa only [metricProjTrace_smul] using ht

theorem metricCut_pencil (hs : IntegralProper P S) {G L : E → E →L[ℝ] E}
    (hG : Continuous G) (hL : Continuous L) {g : E → ℝ} (hg : Continuous g) (a b : ℝ) :
    geoCutMoment H e S (fun x => g x • (a • G x + b • L x)) =
      a * (∫ x, g x * geoProjTrace (geoLiftPlane H e S x) (G x) ∂metricCellMeasure H e S) +
      b * (∫ x, g x * geoProjTrace (geoLiftPlane H e S x) (L x) ∂metricCellMeasure H e S) := by
  rw [geoCutMoment,← integral_const_mul,← integral_const_mul,
    ← integral_add ((metricTrace_weighted H e hs hG hg).const_mul _)
      ((metricTrace_weighted H e hs hL hg).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; rw [metricProjTrace_linear]; ring)

include hf in
theorem metricLineTarget_cut {T : Set (A × A)} (hs : IntegralProper (segreSquare P) T) (k : ℕ) :
    metricLineTarget H e T U σ W k (metricSquareWeight f f) (graphScale k * t) =
      graphScale k ^ 2 * geoCutMoment H.squareModel (squareAxes H e) T
        (metricMixedTest U σ W t f) := by
  have hF : ContDiff ℝ 2 (metricSquareWeight f f) :=
    (metricSquareWeight_trig H e hf hf).smooth.of_le (by simp)
  have h := metricCut_pencil H.squareModel (squareAxes H e) hs
    (continuous_const (y := LinearMap.toContinuousLinearMap (metricLineBlock U σ W)))
    ((geoGradient_smooth hF).continuous_fderiv one_ne_zero) hF.continuous t (t^2/(2*Real.pi))
  unfold metricLineTarget metricMixedTest
  rw [h]
  unfold metricCurveWeightEnergy metricLineTrace geoTangentialDiv
  simp_rw [← mul_div_assoc,integral_div]
  ring

end
end Bogomolov
