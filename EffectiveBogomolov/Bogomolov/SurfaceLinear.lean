import Bogomolov.SurfaceRows

/-! Block decomposition for sums, differences and split pullbacks
with a positive multiple of the Segre square. -/
open Set Module LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem jointLin_inner (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ)
    (i : MetricSlotIndex a d r) (x y : planePair E) :
    (∑ b : Bool, ⟪metricJointLin k U σ a d r (i,b) x,metricJointLin k U σ a d r (i,b) y⟫) =
      graphScale k * ⟪metricSlotLin U σ a d r i x,metricSlotLin U σ a d r i y⟫ := by
  rw [Fintype.sum_bool]
  let V := metricSlotLin U σ a d r i
  change ⟪(2^k:ℕ) • V x,(2^k:ℕ) • V y⟫ + ⟪V x,V y⟫ = graphScale k * ⟪V x,V y⟫
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,graphScale]
  push_cast
  rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  ring

variable [FiniteDimensional ℝ E]

theorem jointLin_gram (k : ℕ) (U : Module.End ℝ E) (σ : Bool) (a d r : ℕ)
    (x y z w : E) :
    let D := arithPadded (adjoint U * U) (a+d) r
    let C := arithSigned σ (adjoint U * U) a
    (∑ i, ⟪metricJointLin k U σ a d r i (WithLp.toLp 2 (x,y)),
      metricJointLin k U σ a d r i (WithLp.toLp 2 (z,w))⟫) =
        graphScale k * (⟪x,D z⟫ + ⟪y,D w⟫ + ⟪x,C w⟫ + ⟪y,C z⟫) := by
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [jointLin_inner]
  rw [← Finset.mul_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [metricSlotLin,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fintype.sum_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ (x y : E) : metricPairLin true (WithLp.toLp 2 (x,y)) = x := rfl
  have h₂ (x y : E) : metricPairLin false (WithLp.toLp 2 (x,y)) = y := rfl
  cases σ <;>
    simp only [arithPadded,arithSigned,metricSignLin,ite_true,Bool.false_eq_true,ite_false,
      LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,one_apply_eq_self,mul_apply_eq_comp,h₁,h₂,map_add,map_sub,
      inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_neg_right,
      real_inner_smul_right,adjoint_inner_right,Nat.cast_add] <;> ring

end
end Bogomolov
