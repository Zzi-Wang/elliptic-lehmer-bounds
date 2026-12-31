import Bogomolov.GeoTanParamIntegral
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! The real area of a complex-linear immersion is its complex Gram
determinant. This also holds for a degenerate differential. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E W ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W]
    [Fintype ι] [DecidableEq ι]

theorem geo_gram_operator_det {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 W]
    [InnerProductSpace 𝕜 E] (A : W →ₗ[𝕜] E) (M : W →ₗ[𝕜] W)
    (h : ∀ x y, inner 𝕜 x (M y) = inner 𝕜 (A x) (A y)) (b : OrthonormalBasis ι 𝕜 W) :
    (gram 𝕜 (fun i => A (b i))).det = LinearMap.det M := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [gram_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,h]
  rfl

attribute [local instance] InnerProductSpace.complexToReal
variable [InnerProductSpace ℂ W] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

theorem geo_complex_jacobian (A : W →L[ℂ] E) (b : OrthonormalBasis ι ℂ W) :
    geoJacobian (A.restrictScalars ℝ) = (gram ℂ (fun i => A (b i))).det.re := by
  let L := A.toLinearMap
  let M := (LinearMap.adjoint L).comp L
  have hm (x y) : inner ℂ x (M y) = inner ℂ (L x) (L y) :=
    LinearMap.adjoint_inner_right L x (L y)
  have hr (x y) : inner ℝ x (M.restrictScalars ℝ y) =
      inner ℝ (L.restrictScalars ℝ x) (L.restrictScalars ℝ y) := by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
    exact congrArg RCLike.re (hm x y)
  let G := gram ℂ (fun i => L (b i))
  have hg := Complex.nonneg_iff.mp (posSemidef_gram ℂ (fun i => L (b i))).det_nonneg
  have he : G.det = (G.det.re:ℂ) := Complex.ext rfl hg.2.symm
  change Real.sqrt (gram ℝ (fun i => L.restrictScalars ℝ (stdOrthonormalBasis ℝ W i))).det =
    G.det.re
  rw [geo_gram_operator_det _ _ hr,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    ← geo_gram_operator_det L M hm b,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact (congrArg norm he).trans (Complex.norm_of_nonneg hg.1)

theorem geo_complex_area {φ : W → E} {z : W} (h : DifferentiableAt ℂ φ z)
    (b : OrthonormalBasis ι ℂ W) :
    areaFactor φ z = (gram ℂ (fun i => fderiv ℂ φ z (b i))).det.re := by
  change geoJacobian (fderiv ℝ φ z) = _
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv,geo_complex_jacobian _ b]

end
end Bogomolov