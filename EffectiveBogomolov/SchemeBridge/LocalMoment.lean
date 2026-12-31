import SchemeBridge.ArithUniform
import Bogomolov.MomentCovariance

/-! The normalized moment of the unsliced subvariety. -/

open Bogomolov Set NumberField MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace SchemeBridge

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    {D : ProjectiveMetricModel P K m} {H : PolarizedModel P}
    {S : Set A} {hs : IntegralProper P S} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j)
    (f : InfinitePlace K → archEuclidean P → ℝ)

def SpectralPair.localMoment (t : ℝ) (n : ℕ) (v : InfinitePlace K) :=
  let G := archFiberModel H v
  let b := D.archAxes H v
  let X := (geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S
  let r := (dimension P S:ℝ)
  let x := (R.left.scale n:ℝ)^2
  let y := (R.right.scale n:ℝ)^2
  let W := R.weights n
  (projectiveDegree P S:ℝ)^2 * metricProjectedForm
    (r⁻¹ • metricProjection G b X (f v))
    (r⁻¹ • metricProjection G b X (fun z => f v z ^ 2))
    (metricMean G b X (f v)) (r⁻¹ * metricLaplacian G b X (f v))
    (D.realRepresentation H v (R.left.op n)) (D.realRepresentation H v (R.right.op n))
    W (W.a*x*t) / horizontalScale W x y

end SchemeBridge
end
