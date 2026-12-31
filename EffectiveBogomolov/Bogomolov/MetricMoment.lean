import Bogomolov.MetricSquareWeight
import Bogomolov.GeoTanPLTarget

/-! Moments of the probability measure and of the weighted tangent
projection on a periodic cycle. These use the original metric at the
given embedding, independent of the two cutting degrees. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def metricBaseBlock (V : Module.End ℝ E) (σ : Bool) (W : SquareWeights) :=
  metricBlock (arithPadded (adjoint V * V) W.b W.l) (arithSigned σ (adjoint V * V) W.b)

def metricMixedTest (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (t : ℝ) (f : E → ℝ)
    (z : WithLp 2 (E × E)) :=
  let F := metricSquareWeight f f
  F z • (t • LinearMap.toContinuousLinearMap (metricLineBlock U σ W) +
    (t^2 / (2*Real.pi)) • fderiv ℝ (∇ F) z)

def metricProjectedForm (Q R : E →L[ℝ] E) (μ ε : ℝ) (U V : Module.End ℝ E)
    (W : SquareWeights) (t : ℝ) :=
  let A := (W.a:ℝ) • (adjoint U * U)
  let B := arithPadded (adjoint V * V) W.b W.l
  let C := (W.b:ℝ) • (adjoint V * V)
  2*t * (((W.p:ℝ)-W.q)*μ*trace ℝ E (Q.toLinearMap*B) -
    trace ℝ E (Q.toLinearMap*A*Q.toLinearMap*C)) +
    t^2/(2*Real.pi) * ε * trace ℝ E (R.toLinearMap*B)

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

def metricMean (S : Set A) (f : E → ℝ) := ∫ x, f x ∂geoProb H e S

def metricProjection (S : Set A) (f : E → ℝ) :=
  ∫ x, f x • (geoLiftPlane H e S x).starProjection ∂geoProb H e S

def metricLaplacian (S : Set A) (f : E → ℝ) :=
  ∫ x, f x * geoTangentialDiv H e S (∇ f) x ∂geoProb H e S

def metricMomentForm (S : Set A) (f : E → ℝ) (U V : Module.End ℝ E)
    (W : SquareWeights) (t : ℝ) :=
  metricProjectedForm (metricProjection H e S f)
    (metricProjection H e S (fun x => f x ^ 2))
    (metricMean H e S f) (metricLaplacian H e S f) U V W t

end
end Bogomolov
