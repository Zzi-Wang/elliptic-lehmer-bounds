import Bogomolov.ProductBilinear

/-! The trace pairing in coordinates of arbitrary real frames. -/

open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] (D C : Module.End ℝ E)

theorem pairProjection_trace (u : κ → E) :
    trace ℝ E ((pairProjection u).toLinearMap * D) = ∑ i, ⟪u i,D (u i)⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [trace_mul_comm,trace_eq_sum_inner _ b]
  simp only [mul_apply_eq_comp,ContinuousLinearMap.coe_coe,pairProjection_apply,
    map_sum,map_smul,inner_sum,real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => b.sum_inner_mul_inner (u i) (D (u i))

theorem pairProjection_cross (u v : κ → E) (hC : C.IsSymmetric) :
    trace ℝ E ((pairProjection u).toLinearMap * C * (pairProjection v).toLinearMap * C) =
      ∑ i, ∑ j, ⟪u i,C (v j)⟫^2 := by
  rw [mul_assoc,mul_assoc,pairProjection_trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_apply_eq_comp,ContinuousLinearMap.coe_coe,pairProjection_apply,
    map_sum,map_smul,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hC,real_inner_comm (C (v j)),sq]

theorem pairForm_frame (u v : κ → E) (hC : C.IsSymmetric) :
    pairForm D C (pairProjection u) (pairProjection v) =
      (∑ i, ⟪u i,D (u i)⟫) * (∑ i, ⟪v i,D (v i)⟫)/4 -
        (∑ i, ∑ j, ⟪u i,C (v j)⟫^2)/2 := by
  rw [pairForm_apply,pairProjection_trace,pairProjection_trace,pairProjection_cross C u v hC]

end
end Bogomolov
