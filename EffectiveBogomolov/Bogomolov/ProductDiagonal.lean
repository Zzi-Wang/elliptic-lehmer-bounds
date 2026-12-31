import Bogomolov.ProductPatch

/-! Orthogonal projection onto the product of two real subspaces. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

def pairDiagonal (X Y : E →L[ℝ] E) : planePair E →L[ℝ] planePair E := pairLinear X Y

theorem pairDiagonal_apply (X Y : E →L[ℝ] E) (z : planePair E) :
    (pairDiagonal X Y z).ofLp = (X z.ofLp.1,Y z.ofLp.2) := rfl

theorem pairLinear_range (U V : W →L[ℝ] E) (z : planePair E) :
    z ∈ LinearMap.range (pairLinear U V).toLinearMap ↔
      z.ofLp.1 ∈ LinearMap.range U.toLinearMap ∧ z.ofLp.2 ∈ LinearMap.range V.toLinearMap := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w.ofLp.1,rfl⟩,⟨w.ofLp.2,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨WithLp.toLp 2 (x,y),(WithLp.prodContinuousLinearEquiv 2 ℝ E E).injective
      (Prod.ext hx hy)⟩

theorem pairDiagonal_projection [FiniteDimensional ℝ E]
    (X Y : Submodule ℝ E) (Z : Submodule ℝ (planePair E))
    (h : ∀ z : planePair E, z ∈ Z ↔ z.ofLp.1 ∈ X ∧ z.ofLp.2 ∈ Y) :
    Z.starProjection = pairDiagonal X.starProjection Y.starProjection := by
  apply ContinuousLinearMap.ext
  intro z
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (h _).mpr ⟨(X.orthogonalProjectionOnto _).prop,(Y.orthogonalProjectionOnto _).prop⟩
  · intro w hw
    rw [WithLp.prod_inner_apply]
    exact (congrArg₂ (· + ·) (X.starProjection_inner_eq_zero z.ofLp.1 _ ((h w).mp hw).1)
      (Y.starProjection_inner_eq_zero z.ofLp.2 _ ((h w).mp hw).2)).trans (zero_add _)

end
end Bogomolov
