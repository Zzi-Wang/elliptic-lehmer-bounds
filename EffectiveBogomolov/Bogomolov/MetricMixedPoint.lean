import Bogomolov.MetricMixedHessian

/-! Pointwise formula for the mixed current on two tangent lines.
Compression cancels all terms in which both forms are restricted
to the same factor. -/

open Set Module LinearMap InnerProductSpace
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : E →L[ℝ] E} (U V : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (hx : MetricLinePlane X (arithPadded (adjoint V * V) W.b W.l))
    (hy : MetricLinePlane Y (arithPadded (adjoint V * V) W.b W.l))

include hx hy in
theorem metricMixed_line :
    let A := (W.a:ℝ) • (adjoint U * U)
    let B := arithPadded (adjoint V * V) W.b W.l
    let C := (W.b:ℝ) • (adjoint V * V)
    geoMixedWeight (metricBaseBlock V σ W) (pairDiagonal X Y)
      (LinearMap.toContinuousLinearMap (metricLineBlock U σ W)) =
    ((W.p:ℝ)-W.q) * (trace ℝ E (X.toLinearMap*B) + trace ℝ E (Y.toLinearMap*B)) -
      2 * trace ℝ E (X.toLinearMap*A*Y.toLinearMap*C) := by
  let A := arithSigned σ (adjoint U * U) W.a
  let C := arithSigned σ (adjoint V * V) W.b
  let d := (W.p:ℝ)-W.q
  have h : (LinearMap.toContinuousLinearMap (metricLineBlock U σ W)).toLinearMap =
      metricBlocks (d • 1) A A (d • 1) := rfl
  dsimp only
  rw [metricBaseBlock,metricMixed_blocks X Y _ C hx.2.2 hy.2.2 _ h,
    metricTrace_reverse_pair hx.1 hy.1 (metricSigned_symmetric V σ W.b)
      (metricSigned_symmetric U σ W.a)]
  simp only [mul_smul_comm,mul_one,map_smul,smul_eq_mul,hx.2.1,hy.2.1]
  unfold d
  cases σ <;> simp only [arithSigned,Bool.false_eq_true,↓reduceIte,mul_neg,neg_mul,smul_neg,neg_neg,
    mul_smul_comm,map_smul,smul_eq_mul] <;> ring

variable {Γ : AddSubgroup E} {f : E → ℝ} (hf : Trig Γ f) (x y : E)

include hx hy hf in
theorem metricMixed_hessian :
    let B := arithPadded (adjoint V * V) W.b W.l
    let C := arithSigned σ (adjoint V * V) W.b
    geoMixedWeight (metricBaseBlock V σ W) (pairDiagonal X Y)
      (fderiv ℝ (∇ (metricSquareWeight f f)) (WithLp.toLp 2 (x,y))) =
    (trace ℝ E (X.toLinearMap*B) * (f x * geoCutWeight Y (fderiv ℝ (∇ f) y)) +
      trace ℝ E (Y.toLinearMap*B) * (f y * geoCutWeight X (fderiv ℝ (∇ f) x))) / 2 -
      2 * ⟪X (∇ f x),C (Y (∇ f y))⟫ := by
  dsimp only
  rw [metricBaseBlock,metricMixed_blocks X Y _ _ hx.2.2 hy.2.2 _
    (metricSquareWeight_blocks hf x y),
    metricTrace_pair_rankOne hx.1 hy.1 (metricSigned_symmetric V σ W.b)]
  simp only [geoCutWeight,mul_smul_comm,map_smul,smul_eq_mul]
  rfl


include hx hy hf in
theorem metricMixed_point (t : ℝ) :
    let A := (W.a:ℝ) • (adjoint U * U)
    let B := arithPadded (adjoint V * V) W.b W.l
    let C := (W.b:ℝ) • (adjoint V * V)
    let C' := arithSigned σ (adjoint V * V) W.b
    geoMixedWeight (metricBaseBlock V σ W) (pairDiagonal X Y)
      (metricMixedTest U σ W t f (WithLp.toLp 2 (x,y))) =
    t * (((W.p:ℝ)-W.q) *
      (trace ℝ E ((f x • X).toLinearMap*B) * f y + f x * trace ℝ E ((f y • Y).toLinearMap*B)) -
      2 * trace ℝ E ((f x • X).toLinearMap*A*(f y • Y).toLinearMap*C)) +
    t^2/(2*Real.pi) *
      ((trace ℝ E ((f x^2 • X).toLinearMap*B) * (f y * geoCutWeight Y (fderiv ℝ (∇ f) y)) +
        (f x * geoCutWeight X (fderiv ℝ (∇ f) x)) * trace ℝ E ((f y^2 • Y).toLinearMap*B)) / 2 -
        2 * ⟪f x • X (∇ f x),C' (f y • Y (∇ f y))⟫) := by
  dsimp only [metricMixedTest]
  rw [metricMixed_linear,metricMixed_line U V σ W hx hy,metricMixed_hessian V σ W hx hy hf x y]
  rw [show metricSquareWeight f f (WithLp.toLp 2 (x,y)) = f x * f y from rfl]
  simp only [ContinuousLinearMap.toLinearMap_smul,smul_mul_assoc,mul_smul_comm,
    map_smul,smul_eq_mul,real_inner_smul_left,real_inner_smul_right]
  ring

end
end Bogomolov
