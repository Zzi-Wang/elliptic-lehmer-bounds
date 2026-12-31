import Bogomolov.MetricDirection

/-! Mixed slot of the complex Hessian against an off-diagonal block.
The two summands come from each tangent vector and its quarter turn. -/

open MeasureTheory Matrix Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [Fintype κ] [DecidableEq κ]

theorem metric_off_contraction (H : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (hH : Hᵀ = H)
    (B : Matrix κ κ ℝ) :
    mixedSlot H (offMatrix B Bᵀ) = -(Bᵀ * H.toBlocks₁₂).trace := by
  have h : H.toBlocks₂₁ = H.toBlocks₁₂ᵀ := by
    ext i j
    exact congrArg (fun A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ =>
      A (Sum.inr i) (Sum.inl j)) hH.symm
  have he : (H.toBlocks₂₁ * B).trace = (Bᵀ * H.toBlocks₁₂).trace := by
    rw [h,← trace_transpose,transpose_mul,transpose_transpose]
  have hm := mixedSlot_block H.toBlocks₁₁ 0 H.toBlocks₁₂ B H.toBlocks₂₁ Bᵀ H.toBlocks₂₂ 0
  rw [fromBlocks_toBlocks,he,trace_zero,mul_zero,zero_mul] at hm
  rw [offMatrix,hm]
  ring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Fintype ι]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    {f g : E → ℝ} {x y : X}

omit [DecidableEq κ] in
theorem TorusSample.row_contraction (x y : X) (A : Matrix κ κ ℝ)
    (a b : κ → ℝ) (h : ∀ i j, A i j = a i * b j) :
    ((M.rowBlock B x y)ᵀ * A).trace =
      ∑ i ∈ B, (∑ k, ⟪M.b i,M.T x k⟫ * a k) * (∑ l, ⟪M.b i,M.T y l⟫ * b l) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,rowBlock,of_apply,h,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq κ] in
theorem TorusSample.rotatedCross
    (ox : Orthonormal ℝ (M.T x)) (oy : Orthonormal ℝ (M.T y))
    (hx : ∀ z ∈ M.plane x, J z ∈ M.plane x) (hy : ∀ z ∈ M.plane y, J z ∈ M.plane y)
    (f g : E → ℝ) (i j : κ) :
    ((M.frameRotation J x)ᵀ * M.tangentCross f g x y * M.frameRotation J y) i j =
      direction (J (M.T x i)) f (M.p x) * direction (J (M.T y j)) g (M.p y) := by
  rw [← M.frameRotation_apply J ox hx i,← M.frameRotation_apply J oy hy j]
  simp only [Matrix.mul_apply,transpose_apply,tangentCross,of_apply,direction,map_sum,map_smul,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq κ] in
theorem TorusSample.verticalDdc_offBlock (L : X → Matrix κ κ ℝ) (f g : E → ℝ) (x y : X) :
    (M.verticalDdc L f g x y).toBlocks₁₂ = (1/(2*π):ℝ) •
      (M.tangentCross f g x y + (L x)ᵀ * M.tangentCross f g x y * L y) := by
  simp only [verticalDdc,verticalHessian,complexPart,fromBlocks_smul,fromBlocks_transpose,
    transpose_zero,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    fromBlocks_add,toBlocks_fromBlocks₁₂,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,smul_zero]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem TorusSample.verticalDdc_off (hJ : ∀ z, J (J z) = -z)
    (ox : Orthonormal ℝ (M.T x)) (oy : Orthonormal ℝ (M.T y))
    (hx : ∀ z ∈ M.plane x, J z ∈ M.plane x) (hy : ∀ z ∈ M.plane y, J z ∈ M.plane y)
    (hf : Trig M.periods f) (hg : Trig M.periods g) :
    mixedSlot (M.verticalDdc (M.frameRotation J) f g x y) (M.curvatureBlock B x y) =
      -(1/(2*π)) * ∑ i ∈ B,
        (M.tangentDerivative (M.b i) f x * M.tangentDerivative (M.b i) g y +
         M.tangentDerivative (J (M.b i)) f x * M.tangentDerivative (J (M.b i)) g y) := by
  rw [curvatureBlock,← M.rowBlock_transpose B x y,metric_off_contraction _
    (M.verticalDdc_symm _ hf hg x y),verticalDdc_offBlock,Matrix.mul_smul,trace_smul,
    smul_eq_mul,Matrix.mul_add,trace_add,Finset.sum_add_distrib,neg_mul]
  rw [M.row_contraction B x y (M.tangentCross f g x y) (fun k => direction (M.T x k) f (M.p x))
      (fun k => direction (M.T y k) g (M.p y)) (fun _ _ => rfl),
    M.row_contraction B x y _
      (fun k => direction (J (M.T x k)) f (M.p x))
      (fun k => direction (J (M.T y k)) g (M.p y)) (M.rotatedCross J ox oy hx hy f g)]
  simp_rw [fun i => M.rotatedDerivative (M.b i) J hJ ox hx,
    fun i => M.rotatedDerivative (M.b i) J hJ oy hy]
  rfl

end
end Bogomolov
