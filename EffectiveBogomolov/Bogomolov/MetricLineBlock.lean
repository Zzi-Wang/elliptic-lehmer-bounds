import Bogomolov.MetricTransportPositive
import Bogomolov.ArithSurfaceGram

/-! The signed mixed term of two adjacent nodes is the tangential
trace of a fixed symmetric block matrix. The power of the graph
appears only as an overall scalar. -/

open Set Module LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def metricBlock (D C : Module.End ℝ E) : Module.End ℝ (WithLp 2 (E × E)) :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap.comp
    ((D.comp (metricPairLin true) + C.comp (metricPairLin false)).prod
      (C.comp (metricPairLin true) + D.comp (metricPairLin false)))

theorem metricBlock_apply (D C : Module.End ℝ E) (z : (WithLp 2 (E × E))) :
    (metricBlock D C z).ofLp = (D z.ofLp.1 + C z.ofLp.2,C z.ofLp.1 + D z.ofLp.2) := rfl

theorem metricBlock_inner (D C : Module.End ℝ E) (z w : (WithLp 2 (E × E))) :
    ⟪z,metricBlock D C w⟫ =
      ⟪z.ofLp.1,D w.ofLp.1⟫ + ⟪z.ofLp.2,D w.ofLp.2⟫ +
      ⟪z.ofLp.1,C w.ofLp.2⟫ + ⟪z.ofLp.2,C w.ofLp.1⟫ := by
  rw [WithLp.prod_inner_apply,metricBlock_apply]
  simp only [inner_add_right]
  abel

variable [FiniteDimensional ℝ E]

def metricLineBlock (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) :=
  metricBlock (((W.p:ℝ) - W.q) • 1) (arithSigned σ (adjoint U * U) W.a)

theorem metricLineBlock_energy (U : Module.End ℝ E) (σ : Bool) (W : SquareWeights) (z : (WithLp 2 (E × E))) :
    ⟪z,metricLineBlock U σ W z⟫ = metricLineEnergy U σ W z := by
  have h : metricSignLin σ z = if σ then z.ofLp.1 + z.ofLp.2 else z.ofLp.1 - z.ofLp.2 := by
    cases σ <;> rfl
  rw [metricLineBlock,metricBlock_inner,metricLineEnergy,metricSignEnergy,metricSplitEnergy,
    h,← metricProduct_norm z]
  cases σ <;> simp only [arithSigned,Bool.false_eq_true,↓reduceIte,LinearMap.smul_apply,
    one_apply_eq_self,LinearMap.neg_apply,mul_apply_eq_comp,inner_neg_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,adjoint_inner_right,map_add,map_sub,
    norm_add_sq_real,norm_sub_sq_real,real_inner_comm (U z.ofLp.2) (U z.ofLp.1)] <;> ring


variable {V R : Type*} [NormedAddCommGroup V] [NormedAddCommGroup R]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] {U : Module.End ℝ E}
    {k N i : ℕ} {σ : Bool} {W : SquareWeights}
    {L : (WithLp 2 (E × E)) ≃L[ℝ] V} {M : (WithLp 2 (E × E)) ≃L[ℝ] R}
    (hi : i+2 ≤ 2*N)
    (hL : ∀ z, ‖L z‖^2 = graphScale k * metricNodeEnergy U σ W N (i+2) z)
    (hM : ∀ z, ‖M z‖^2 = graphScale k * metricNodeEnergy U σ W N i z)

include hi hL hM in
theorem metricLineBlock_trace (T : Submodule ℝ (WithLp 2 (E × E))) :
    geoProjTrace T (geoGramOp (E := V) (W := (WithLp 2 (E × E))) L.toContinuousLinearMap) / 2 -
      geoProjTrace T (geoGramOp (E := R) (W := (WithLp 2 (E × E))) M.toContinuousLinearMap) / 2 =
    graphScale k * geoProjTrace T (LinearMap.toContinuousLinearMap (metricLineBlock U σ W)) := by
  let b := stdOrthonormalBasis ℝ T
  rw [geoProjTrace_basis b,geoProjTrace_basis b,geoProjTrace_basis b,
    ← sub_div,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [geoGramOp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  change (‖L (b j).val‖^2 - ‖M (b j).val‖^2)/2 = graphScale k * ⟪(b j).val,metricLineBlock U σ W (b j).val⟫
  rw [hL,hM,metricLineBlock_energy,← mul_sub,metricNodeEnergy_step U σ W hi]
  ring

end
end Bogomolov
