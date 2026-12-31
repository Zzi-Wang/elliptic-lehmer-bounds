import Bogomolov.MetricMixedTest
import Bogomolov.ProductDiagonal
import Bogomolov.ProductGram

/-! Mixed trace in an orthogonal direct sum. All four entries of
the test tensor are retained, including the mixed Hessian terms. -/

open Set Module LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def metricBlocks (D B C A : Module.End ℝ E) : Module.End ℝ (planePair E) :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap.comp
    ((D.comp (metricPairLin true) + B.comp (metricPairLin false)).prod
      (C.comp (metricPairLin true) + A.comp (metricPairLin false)))

theorem metricBlocks_apply (D B C A : Module.End ℝ E) (z : (planePair E)) :
    (metricBlocks D B C A z).ofLp = (D z.ofLp.1 + B z.ofLp.2,C z.ofLp.1 + A z.ofLp.2) := rfl

theorem metricBlocks_inner (D B C A : Module.End ℝ E) (z w : (planePair E)) :
    ⟪z,metricBlocks D B C A w⟫ =
      ⟪z.ofLp.1,D w.ofLp.1⟫ + ⟪z.ofLp.2,A w.ofLp.2⟫ +
      ⟪z.ofLp.1,B w.ofLp.2⟫ + ⟪z.ofLp.2,C w.ofLp.1⟫ := by
  rw [WithLp.prod_inner_apply,metricBlocks_apply]
  simp only [inner_add_right]
  abel

theorem metricBlocks_mul (D B C A S T U V : Module.End ℝ E) :
    metricBlocks D B C A * metricBlocks S T U V =
      metricBlocks (D*S+B*U) (D*T+B*V) (C*S+A*U) (C*T+A*V) := by
  apply LinearMap.ext
  intro z
  apply (WithLp.linearEquiv 2 ℝ (E × E)).injective
  change ((metricBlocks D B C A * metricBlocks S T U V) z).ofLp =
    (metricBlocks (D*S+B*U) (D*T+B*V) (C*S+A*U) (C*T+A*V) z).ofLp
  simp only [mul_apply_eq_comp,metricBlocks_apply,map_add,LinearMap.add_apply]
  exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)

theorem metricBlocks_pair (X Y : E →L[ℝ] E) :
    (pairDiagonal X Y).toLinearMap = metricBlocks X.toLinearMap 0 0 Y.toLinearMap := by
  apply LinearMap.ext
  intro z
  apply (WithLp.linearEquiv 2 ℝ (E × E)).injective
  change (pairDiagonal X Y z).ofLp = (metricBlocks X.toLinearMap 0 0 Y.toLinearMap z).ofLp
  simp only [pairDiagonal_apply,metricBlocks_apply,LinearMap.zero_apply,add_zero,zero_add]
  rfl

theorem metricBlocks_eq (D C : Module.End ℝ E) : metricBlock D C = metricBlocks D C C D := rfl

variable [FiniteDimensional ℝ E]

theorem metricBlocks_trace (D B C A : Module.End ℝ E) :
    trace ℝ (planePair E) (metricBlocks D B C A) = trace ℝ E D + trace ℝ E A := by
  let b := stdOrthonormalBasis ℝ E
  rw [trace_eq_sum_inner _ (b.prod b),trace_eq_sum_inner _ b,trace_eq_sum_inner _ b,
    Fintype.sum_sum_type]
  simp_rw [metricBlocks_inner]
  simp


theorem metricMixed_blocks (X Y : E →L[ℝ] E) (D C : Module.End ℝ E)
    (hx : X.toLinearMap * D * X.toLinearMap =
      (trace ℝ E (X.toLinearMap * D) / 2) • X.toLinearMap)
    (hy : Y.toLinearMap * D * Y.toLinearMap =
      (trace ℝ E (Y.toLinearMap * D) / 2) • Y.toLinearMap)
    (G : planePair E →L[ℝ] planePair E) {A B N M : Module.End ℝ E}
    (hg : G.toLinearMap = metricBlocks A B N M) :
    geoMixedWeight (metricBlock D C) (pairDiagonal X Y) G =
      (trace ℝ E (X.toLinearMap * D) * trace ℝ E (Y.toLinearMap * M) +
        trace ℝ E (Y.toLinearMap * D) * trace ℝ E (X.toLinearMap * A)) / 2 -
      (trace ℝ E (X.toLinearMap * C * Y.toLinearMap * N) +
        trace ℝ E (Y.toLinearMap * C * X.toLinearMap * B)) := by
  rw [geoMixedWeight,metricBlocks_pair,metricBlocks_eq,hg]
  simp only [metricBlocks_mul,zero_mul,mul_zero,add_zero,zero_add,metricBlocks_trace,hx,hy,
    smul_mul_assoc,map_add,map_smul,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem metricMixed_linear (L : Module.End ℝ E) (Q G H : E →L[ℝ] E) (a b c : ℝ) :
    geoMixedWeight L Q (a • (b • G + c • H)) =
      a * (b * geoMixedWeight L Q G + c * geoMixedWeight L Q H) := by
  simp only [geoMixedWeight,ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add,mul_smul_comm,mul_add,map_smul,map_add,smul_eq_mul]
  ring


theorem metricTrace_reverse {X Y C A : Module.End ℝ E}
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hc : C.IsSymmetric) (ha : A.IsSymmetric) :
    trace ℝ E (X*C*Y*A) = trace ℝ E (X*A*Y*C) := by
  rw [mul_assoc (X*C),mul_assoc X,trace_mul_comm ℝ X,← mul_assoc]
  let b := stdOrthonormalBasis ℝ E
  rw [trace_eq_sum_inner _ b,trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_apply_eq_comp]
  rw [← hc,← hy,← ha,← hx,real_inner_comm]

theorem metricTrace_reverse_pair {X Y C A : Module.End ℝ E}
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hc : C.IsSymmetric) (ha : A.IsSymmetric) :
    trace ℝ E (X*C*Y*A) + trace ℝ E (Y*C*X*A) = 2*trace ℝ E (X*A*Y*C) := by
  have h : trace ℝ E (Y*C*X*A) = trace ℝ E (X*A*Y*C) := by
    rw [mul_assoc (Y*C),trace_mul_comm,← mul_assoc]
  rw [h,metricTrace_reverse hx hy hc ha,two_mul]

end
end Bogomolov
