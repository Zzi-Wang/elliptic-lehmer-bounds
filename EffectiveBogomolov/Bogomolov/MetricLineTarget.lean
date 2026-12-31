import Bogomolov.MetricLineBlock

/-! The first and second variations on signed product curves. The
target is computed on the original Segre square and has no dependence
on the position of the adjacent interval. -/

open Set Module MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e)

omit [FiniteDimensional ℝ E] in
include he in
theorem metricSquare_hermitian :
    GeoHermitian H.squareModel.toKummerPresentation (squareAxes H e) := by
  intro z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← metricProduct_norm,← metricProduct_norm]
  change ‖e (squareForward H (Complex.I • z)).1‖^2 + ‖e (squareForward H (Complex.I • z)).2‖^2 =
    ‖e (squareForward H z).1‖^2 + ‖e (squareForward H z).2‖^2
  rw [map_smul,Prod.smul_fst,Prod.smul_snd,he,he]

variable [MeasurableSpace E] [BorelSpace E]

def metricLineTrace (S : Set (A × A)) (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (z : WithLp 2 (E × E)) :=
  geoProjTrace (geoLiftPlane H.squareModel (squareAxes H e) S z)
    (LinearMap.toContinuousLinearMap (metricLineBlock U σ W))

def metricLineTarget (S : Set (A × A)) (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (k : ℕ) (F : WithLp 2 (E × E) → ℝ) (t : ℝ) :=
  t * graphScale k *
    (∫ z, F z * metricLineTrace H e S U σ W z
      ∂metricCellMeasure H.squareModel (squareAxes H e) S) +
    t^2 * metricCurveWeightEnergy H.squareModel (squareAxes H e) S F

variable {H} {J J' V R : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    [NormedAddCommGroup V] [NormedAddCommGroup R]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] {U : Module.End ℝ E}
    {k N i : ℕ} {σ : Bool} {W : SquareWeights}
    (D : MetricPresentation H.squareModel J V) (D' : MetricPresentation H.squareModel J' R)
    (hi : i+2 ≤ 2*N)
    (hD : ∀ z, ‖D.change (squareAxes H e) z‖^2 = graphScale k * metricNodeEnergy U σ W N (i+2) z)
    (hD' : ∀ z, ‖D'.change (squareAxes H e) z‖^2 = graphScale k * metricNodeEnergy U σ W N i z)
    {S : Set (A × A)} (hs : IntegralProper (segreSquare P) S) (hd : dimension (segreSquare P) S = 1)

include he hi hD hD' hs hd in
theorem metricNode_dilation :
    ∀ᵐ z ∂metricCellMeasure H.squareModel (squareAxes H e) S,
      D.dilation (squareAxes H e) S z - D'.dilation (squareAxes H e) S z =
        graphScale k * metricLineTrace H e S U σ W z := by
  have he' := metricSquare_hermitian H e he
  filter_upwards [metricCellMeasure_regular H.squareModel (squareAxes H e) hs] with z hz
  rw [D.dilation_trace _ he' hs hd hz,D'.dilation_trace _ he' hs hd hz]
  exact metricLineBlock_trace hi hD hD' _

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace R] [BorelSpace R]
    {F : WithLp 2 (E × E) → ℝ} (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ x, F (g+x) = F x)

include he hi hD hD' hs hd hF hp in
theorem metricNode_variation (t : ℝ) :
    metricCurveVariation D.model D.axes S (F ∘ (D.change (squareAxes H e)).symm) t +
      metricCurveVariation D'.model D'.axes S (F ∘ (D'.change (squareAxes H e)).symm) (-t) =
        metricLineTarget H e S U σ W k F t := by
  have he' := metricSquare_hermitian H e he
  let b := squareAxes H e
  let μ := metricCellMeasure H.squareModel b S
  have ha : (∫ x, D.dilation b S x * F x ∂μ) - (∫ x, D'.dilation b S x * F x ∂μ) =
      graphScale k * (∫ x, F x * metricLineTrace H e S U σ W x ∂μ) := by
    rw [← integral_sub (D.integrable_test b hF hp hs) (D'.integrable_test b hF hp hs),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [metricNode_dilation e he D D' hi hD hD' hs hd] with z hz
    rw [← sub_mul,hz]
    ring
  rw [D.variation _ hF hp he' hs hd,D'.variation _ hF hp he' hs hd,metricLineTarget,
    mul_assoc t (graphScale k),← ha]
  ring

end
end Bogomolov
