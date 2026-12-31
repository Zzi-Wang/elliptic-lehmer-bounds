import Bogomolov.MetricJoint

/-! The quartic tuple for a joint embedding is built before fixing
a rigidification. Its Green function is exactly additive, including
on representatives with independent scalar factors. -/

open Set Filter Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I A Y F ι : Type*} [Field F] [Fintype I] [AddCommGroup A] [AddCommGroup Y]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {P : A → I → F} {u : ι → Y →+ A}
    (G : PolarizedModel (metricJoint P u)) (Q : QuarticLift I F m)
    (hQ : Q.represents P)

include G hQ in
theorem metricJoint_lift [IsAlgClosed F] :
    ∃ (n : ℕ) (D : QuarticLift (ι → I) F n), D.represents (metricJoint P u) ∧
      ∀ y, D.step (metricJoint P u y) = metricTensorPoint (fun i => Q.step (P (u i y))) := by
  obtain ⟨p,hp,he⟩ := metricTensorPoint_forms ι Q.forms Q.forms_homogeneous
  have hh (x : Y) : formsEval p (metricJoint P u x) =
      metricTensorPoint (fun i => Q.step (P (u i x))) := by
    have h := he (fun i => P (u i x))
    simp_rw [show ∀ v, formsEval Q.forms v = Q.step v from Q.eval_forms] at h
    exact h
  have hi (y) : ∃ c : F, c ≠ 0 ∧
      formsEval p (metricJoint P u y) = c • metricJoint P u (2 • y) := by
    choose a ha he' using fun i => hQ.2.2 (u i y)
    refine ⟨∏ i, a i,Finset.prod_ne_zero_iff.mpr fun _ _ => ha _,?_⟩
    rw [hh]
    simp_rw [he']
    rw [metricTensorPoint_smul]
    funext k
    simp only [metricTensorPoint,metricJoint,Pi.smul_apply,map_nsmul]
  obtain ⟨n,q,hq,hc⟩ := homogeneous_certificate G.closed p hp (by
    intro y
    obtain ⟨c,hc,he⟩ := hi y
    change formsEval p (metricJoint P u y) ≠ 0
    rw [he]
    exact smul_ne_zero hc (G.nonzero _))
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  obtain ⟨b,hb⟩ := homogeneousEval_of_poly q hq
  let D : QuarticLift (ι → I) F n := ⟨a,b⟩
  have hD (x) : D.step x = formsEval p x := funext (ha x)
  refine ⟨n,D,⟨G.nonzero,fun x i => ?_,fun x => ?_⟩,fun x => (hD _).trans (hh x)⟩
  · simpa only [D,QuarticLift.step,ha,hb] using hc x i
  · rw [hD]
    exact hi x

variable (D : QuarticLift (ι → I) F n) (hD : D.represents (metricJoint P u))
    (he : ∀ y, D.step (metricJoint P u y) = metricTensorPoint (fun i => Q.step (P (u i y))))

include hQ he in
theorem metricJoint_iterate (x : Y) (k : ℕ) :
    D.step^[k] (metricJoint P u x) = metricTensorPoint (fun i => Q.step^[k] (P (u i x))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    choose c hc hy using fun i => Q.orbit hQ (u i x) k
    have he' (i) : Q.step^[k] (P (u i x)) = c i • P (u i ((2^k:ℕ) • x)) := by
      rw [map_nsmul,hy]
    simp_rw [Function.iterate_succ_apply',ih,he',Q.step_scale]
    rw [metricTensorPoint_smul,metricTensorPoint_smul,D.step_scale,Finset.prod_pow]
    exact congrArg ((∏ i, c i)^4 • ·) (he ((2^k:ℕ) • x))

include hQ hD he in
theorem metricJoint_green (w : AbsoluteValue F ℝ) (x : Y) :
    D.green w (metricJoint P u x) = ∑ i, Q.green w (P (u i x)) := by
  apply tendsto_nhds_unique (D.green_limit w (D.valid_of_represents hD x))
  have h (i) := Q.green_limit w (Q.valid_of_represents hQ (u i x))
  apply (tendsto_finsetSum Finset.univ (fun i _ => h i)).congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only [QuarticLift.stage]
  rw [metricJoint_iterate Q hQ D he,metricTensorPoint_log w
    (fun i => (Q.valid_iterate (Q.valid_of_represents hQ (u i x)) k).1),Finset.mul_sum]

include hQ hD he in
theorem metricJoint_green_scale (w : AbsoluteValue F ℝ) (x : Y) (s : ι → F) (hs : ∀ i, s i ≠ 0) :
    D.green w (metricTensorPoint (fun i => s i • P (u i x))) =
      ∑ i, Q.green w (s i • P (u i x)) := by
  rw [metricTensorPoint_smul]
  change D.green w ((∏ i, s i) • metricJoint P u x) = _
  rw [D.green_scale w (D.valid_of_represents hD x)
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => hs _)),metricJoint_green Q hQ D hD he,map_prod,
    Real.log_prod (fun _ _ => w.ne_zero_iff.mpr (hs _))]
  simp_rw [fun i => Q.green_scale w (Q.valid_of_represents hQ (u i x)) (hs i),
    Finset.sum_add_distrib]

include hQ hD he in
theorem metricJoint_green_error (w : AbsoluteValue F ℝ) {B : ℝ}
    (h : ∀ a, |Q.green w (P a) - coordLog w (P a)| ≤ B) (x : Y) :
    |D.green w (metricJoint P u x) - coordLog w (metricJoint P u x)| ≤
      (Fintype.card ι : ℝ)*B := by
  have hlog : coordLog w (metricJoint P u x) = ∑ i, coordLog w (P (u i x)) :=
    metricTensorPoint_log w (v := fun i => P (u i x)) (fun _ => hQ.1 _)
  rw [hlog,metricJoint_green Q hQ D hD he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h (u i x))

end
end Bogomolov
