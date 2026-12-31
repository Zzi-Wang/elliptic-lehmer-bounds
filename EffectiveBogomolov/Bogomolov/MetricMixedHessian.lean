import Bogomolov.MetricLineProjection
import Bogomolov.MetricDirection
import Bogomolov.MetricVerticalHessian

/-! All four entries of the Hessian of the product test in the
Euclidean direct sum. The two mixed entries are rank-one operators. -/

open Set Module LinearMap InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem metricHessian_apply {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x v w : V) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  let a := ContinuousLinearMap.apply ℝ ℝ v
  have h := a.hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : AddSubgroup E} {f : E → ℝ}
    (hf : Trig Γ f)

include hf in
theorem metricSquareWeight_hessian (z u v : planePair E) :
    ⟪v,fderiv ℝ (∇ (metricSquareWeight f f)) z u⟫ =
      f z.ofLp.1 * ⟪v.ofLp.2,fderiv ℝ (∇ f) z.ofLp.2 u.ofLp.2⟫ +
      ⟪∇ f z.ofLp.1,u.ofLp.1⟫ * ⟪∇ f z.ofLp.2,v.ofLp.2⟫ +
      (⟪∇ f z.ofLp.1,v.ofLp.1⟫ * ⟪∇ f z.ofLp.2,u.ofLp.2⟫ +
        ⟪v.ofLp.1,fderiv ℝ (∇ f) z.ofLp.1 u.ofLp.1⟫ * f z.ofLp.2) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap
  have h₀ : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  have h₁ : ContDiff ℝ 2 (metricProductWeight f f) :=
    (h₀.comp contDiff_fst).mul (h₀.comp contDiff_snd)
  have h₂ : ContDiff ℝ 2 (metricSquareWeight f f) := h₁.comp L.contDiff
  rw [geoGradient_derivative h₂,geoGradient_derivative h₀,geoGradient_derivative h₀,
    show metricSquareWeight f f = metricProductWeight f f ∘ L from rfl,
    metricHessian_linear L h₁.contDiffAt,← metricHessian_apply h₁]
  have h := productWeight_hessian hf hf z.ofLp v.ofLp u.ofLp
  have hd (x u v : E) : direction v (direction u f) x = fderiv ℝ (fderiv ℝ f) x v u :=
    metricHessian_apply h₀ x u v
  rw [hd,hd] at h
  simp only [inner_gradient_left]
  exact h


include hf in
theorem metricSquareWeight_blocks (x y : E) :
    (fderiv ℝ (∇ (metricSquareWeight f f)) (WithLp.toLp 2 (x,y))).toLinearMap =
    metricBlocks
      (f y • (fderiv ℝ (∇ f) x).toLinearMap)
      (rankOne ℝ (∇ f x) (∇ f y)).toLinearMap
      (rankOne ℝ (∇ f y) (∇ f x)).toLinearMap
      (f x • (fderiv ℝ (∇ f) y).toLinearMap) := by
  apply LinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [metricBlocks_inner]
  simp only [LinearMap.smul_apply,ContinuousLinearMap.coe_coe,rankOne_apply,
    real_inner_smul_right,metricSquareWeight_hessian hf]
  simp only [real_inner_comm v.ofLp.1 (∇ f x),real_inner_comm v.ofLp.2 (∇ f y)]
  ring

theorem metricTrace_rankOne (A : Module.End ℝ E) (x y : E) :
    trace ℝ E (A*(rankOne ℝ x y).toLinearMap) = ⟪y,A x⟫ := by
  have h : A*(rankOne ℝ x y).toLinearMap = (rankOne ℝ (A x) y).toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [mul_apply_eq_comp,ContinuousLinearMap.coe_coe,rankOne_apply,map_smul]
  rw [h,trace_rankOne]

theorem metricTrace_pair_rankOne {X Y C : Module.End ℝ E}
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hc : C.IsSymmetric) (x y : E) :
    trace ℝ E (X*C*Y*(rankOne ℝ y x).toLinearMap) +
      trace ℝ E (Y*C*X*(rankOne ℝ x y).toLinearMap) = 2*⟪X x,C (Y y)⟫ := by
  rw [metricTrace_rankOne,metricTrace_rankOne]
  simp only [mul_apply_eq_comp]
  rw [← hx,← hy,← hc (Y y),real_inner_comm (C (Y y)),two_mul]

end
end Bogomolov
