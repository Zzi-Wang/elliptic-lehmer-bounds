import Bogomolov.MetricAreaImage
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Jacobians in the Euclidean direct sum of two parametrized patches. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

abbrev planePair (E : Type*) := WithLp 2 (E × E)

def pairUp (f g : W → E) (z : planePair W) : planePair E :=
  WithLp.toLp 2 (f z.ofLp.1,g z.ofLp.2)

def pairLinear (U V : W →L[ℝ] E) : planePair W →L[ℝ] planePair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
    ((U.prodMap V).comp (WithLp.prodContinuousLinearEquiv 2 ℝ W W).toContinuousLinearMap)

theorem pairLinear_apply (U V : W →L[ℝ] E) (z : planePair W) :
    pairLinear U V z = WithLp.toLp 2 (U z.ofLp.1,V z.ofLp.2) := rfl

theorem pairLinear_injective {U V : W →L[ℝ] E} (hu : Function.Injective U)
    (hv : Function.Injective V) : Function.Injective (pairLinear U V) := by
  intro x y h
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ W W).injective
    (Prod.ext (hu (congrArg (fun w => w.ofLp.1) h)) (hv (congrArg (fun w => w.ofLp.2) h)))

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]

theorem pairLinear_jacobian (U V : W →L[ℝ] E) :
    geoJacobian (pairLinear U V) = geoJacobian U * geoJacobian V := by
  let b := stdOrthonormalBasis ℝ W
  let G (L : W →L[ℝ] E) := gram ℝ (fun i => L (b i))
  have he : gram ℝ (fun i => pairLinear U V ((b.prod b) i)) =
      fromBlocks (G U) 0 0 (G V) := by
    ext i j
    cases i <;> cases j <;>
      simp [G,gram_apply,pairLinear_apply,WithLp.prod_inner_apply]
  rw [metricPlaneFactor_basis _ (b.prod b),metricPlaneFactor,he,det_fromBlocks_zero₂₁,
    Real.sqrt_mul (Matrix.posSemidef_gram ℝ _).det_nonneg]
  rfl

end
end Bogomolov
