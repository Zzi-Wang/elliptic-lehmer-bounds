import Bogomolov.MetricJointOperator

/-! Realization of every interpolation node by a polarized projective
embedding. Its metric error is uniform in the iterate, and the exact
dilation is expressed in the original tangent coordinates. -/

open Set Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : A → I → ℂ} (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {m : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)
    (u : GeoAlgebraicEnd P) {U : Module.End ℝ E}
    (hU : ∀ z, geoUniform H e (U z) = u.toAddMonoidHom (geoUniform H e z))

def metricNodeError (Q : QuarticLift I ℂ m) (W : SquareWeights) (N : ℕ) :=
  (metricNodeSize W N:ℝ) * (Real.log (Q.factor complexValue)/3)

include hQ he hU in
theorem metricNode_presentation (k : ℕ) (σ : Bool) (W : SquareWeights)
    {N i : ℕ} (hn : 0 < N) (hi : i ≤ 2*N) :
    ∃ D : MetricPresentation H.squareModel (MetricNodeIndex W N i → I)
        (archEuclidean (segreSquare P)),
      D.coords = metricJoint P (metricNodeMap k u.toAddMonoidHom σ W N i) ∧
      (∀ y, |D.lift.green complexValue (D.coords y) - coordLog complexValue (D.coords y)| ≤
        metricNodeError Q W N) ∧
      (∀ z, ‖D.change (squareAxes H e) z‖^2 =
        graphScale k * metricNodeEnergy U σ W N i z) := by
  let v := metricNodeMap k u.toAddMonoidHom σ W N i
  have hr : MetricRows (segreSquare P) (metricJoint P v) :=
    metricJointMap_rows P k u.toAddMonoidHom σ _ _
      (lt_of_lt_of_le (by omega) (metricNodeR_lower W N i))
  obtain ⟨D,hc,hg,hb⟩ := metricJoint_presentation H H.squareModel (squareAxes H e) e v Q hQ he
    (metricNodeLin k U σ W N i) (metricNodeLin_uniform H e hU k σ W N i)
    (metricNode_regular H u k σ W N i) hr
  refine ⟨D,hc,fun y => ?_,fun z => ?_⟩
  · have hlog : coordLog complexValue (D.coords y) = ∑ j, coordLog complexValue (P (v j y)) := by
      rw [hc]
      exact metricTensorPoint_log complexValue (v := fun j => P (v j y)) (fun _ => H.nonzero _)
    rw [hlog,hg,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => metricGreen_error Q hQ (v j y)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (metricNodeSize_bound W hi))
      ((abs_nonneg _).trans (metricGreen_error Q hQ 0))
  · rw [← real_inner_self_eq_norm_sq,hb,← metricNodeLin_energy]
    exact Finset.sum_congr rfl fun j _ => real_inner_self_eq_norm_sq _


variable {B F : Type*} [AddCommGroup B] [Field F] {R : B → I → F}
    (τ : F →+* ℂ) (f : B →+ A) (v : B →+ B)
    (hf : ∀ x, u.toAddMonoidHom (f x) = f (v x))
    (hR : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ P (f x) = c • (τ ∘ R x))

def metricPairExtension (S : Set (B × B)) (x : S) := (f x.val.1,f x.val.2)

include hQ he hU hf hR in
theorem metricNode_extension (k : ℕ) (σ : Bool) (W : SquareWeights)
    {N i : ℕ} (hn : 0 < N) (hi : i ≤ 2*N) (S : Set (B × B)) :
    ∃ D : MetricPresentation H.squareModel (MetricNodeIndex W N i → I)
        (archEuclidean (segreSquare P)),
      (∀ x, ∃ c : ℂ, c ≠ 0 ∧ D.coords (metricPairExtension f S x) =
        c • (τ ∘ arith_slice (metricJoint R (metricNodeMap k v σ W N i)) S x)) ∧
      (∀ y, |D.lift.green complexValue (D.coords y) - coordLog complexValue (D.coords y)| ≤
        metricNodeError Q W N) ∧
      (∀ z, ‖D.change (squareAxes H e) z‖^2 =
        graphScale k * metricNodeEnergy U σ W N i z) := by
  obtain ⟨D,hc,hg,hb⟩ := metricNode_presentation H e Q hQ he u hU k σ W hn hi
  refine ⟨D,fun x => ?_,hg,hb⟩
  rw [hc]
  exact metricNode_natural f hf τ hR σ W N i k x.val

end
end Bogomolov
