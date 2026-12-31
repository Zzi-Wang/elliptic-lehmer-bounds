import Bogomolov.ArithMomentScale
import Bogomolov.MetricMixedMoment

/-! A local index term on a signed product curve is recovered from
the two mixed-current estimates, with the graph and section powers
all explicit. -/
namespace Bogomolov
open Set MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {T : Set A} {U : Set (A × A)} (ht : IntegralProper P T)
    (hd : dimension P T = 1) (hu : IntegralProper (segreSquare P) U)
    (he : GeoHermitian H.toKummerPresentation e) {f : E → ℝ}
    (hf : Trig (geoPeriods H e) f) (A₀ B₀ : Module.End ℝ E)
    (hb : ∀ x, B₀ (geoImag H.toKummerPresentation e x) = geoImag H.toKummerPresentation e (B₀ x))
    (σ : Bool) (W : SquareWeights) (t : ℝ) {r k l l' : ℕ}

include ht hd hu he hf hb in
theorem arith_moment_cut (hl : 0 < l) (hl' : 0 < l') {x y D Z δ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (hM : geoMass H e T = l * graphScale k ^ r * D)
    (hc : GeoCutApprox H.squareModel (squareAxes H e) (T ×ˢ T) U
      (metricBaseBlock B₀ σ W) (metricMixedTest A₀ σ W (W.a*x*t) f)
      (l' * graphScale k) δ)
    (hr : |metricMomentForm H e T f A₀ B₀ W (W.a*x*t) - Z| ≤ δ) :
    |metricLineTarget H e U A₀ σ W k (metricSquareWeight f f) (arithTwistScale W k x*t) /
      arithIndexScale W (1+r) k l l' x y -
      D^2 * Z / horizontalScale W x y| ≤ D^2 * (δ+δ) / horizontalScale W x y := by
  rw [arithTwistScale,mul_assoc,metricLineTarget_cut A₀ σ W (W.a*x*t) H e hf hu]
  rw [GeoCutApprox,metricMixed_moment H e ht hd he hf A₀ B₀ hb σ W (W.a*x*t),
    arith_pair_cell_mass H e ht,metricCellMeasure_mass H e hd] at hc
  exact arith_square_normalize W hl hl' hx hy hD hM hc hr

end
end Bogomolov
