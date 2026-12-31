import Bogomolov.MetricRigidLift

/-! Change of the rigidification. Multiplying the quartic tuple by a
scalar shifts its canonical Green function by one third of the logarithm
of the scalar. This applies to the arbitrary representative of the
origin provided by geometric base change. -/

namespace Bogomolov
noncomputable section

variable {I K A : Type*} [Field K] [Fintype I] {m : ℕ}
    (Q : QuarticLift I K m) {c : K}

def QuarticLift.adjust (c : K) : QuarticLift I K m :=
  ⟨c • Q.coeff,c⁻¹ • Q.inverse⟩

theorem metric_eval_coeff_smul {J : Type*} {d : ℕ} (c : K)
    (a : J × (Fin d → I) → K) (x : I → K) :
    homogeneousEval (c • a) x = c • homogeneousEval a x := by
  ext; simp [homogeneousEval,Finset.mul_sum,mul_assoc]

theorem QuarticLift.adjust_step (c : K) (x : I → K) :
    (Q.adjust c).step x = c • Q.step x :=
  metric_eval_coeff_smul c _ _

theorem QuarticLift.adjust_certified (hc : c ≠ 0) {x : I → K} (hx : Q.certified x) :
    (Q.adjust c).certified x := by
  intro i
  rw [← hx i,Q.adjust_step]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjust,metric_eval_coeff_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm,inv_mul_cancel₀ hc,one_mul]

theorem QuarticLift.adjust_valid (hc : c ≠ 0) {x : I → K} (hx : Q.valid x) :
    (Q.adjust c).valid x := by
  refine ⟨hx.1,fun n => Q.adjust_certified hc ?_⟩
  have h : Q.valid ((Q.adjust c).step^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply',Q.adjust_step]
      exact Q.valid_scale (Q.valid_step ih) hc
  exact h.2 0

theorem QuarticLift.adjust_green (hc : c ≠ 0) (v : AbsoluteValue K ℝ)
    {x : I → K} (hx : Q.valid x) :
    (Q.adjust c).green v x = Q.green v x + Real.log (v c) / 3 := by
  let R := Q.adjust c
  let g (y : I → K) := R.green v y - Real.log (v c) / 3
  have h (y : I → K) (hy : Q.valid y) : g (Q.step y) = 4 * g y := by
    have he := R.green_step v (Q.adjust_valid hc hy)
    rw [show R.step y = c • Q.step y from Q.adjust_step c y,
      R.green_scale v (Q.adjust_valid hc (Q.valid_step hy)) hc] at he
    unfold g
    linarith
  have hb : ∃ B, ∀ y, Q.valid y → |g y - coordLog v y| ≤ B := by
    refine ⟨Real.log (R.factor v)/3 + |Real.log (v c)/3|,fun y hy => ?_⟩
    have e := R.green_error v (Q.adjust_valid hc hy) 0
    rw [QuarticLift.stage,pow_zero,one_mul,Function.iterate_zero_apply,abs_sub_comm,
      mul_one] at e
    unfold g
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add_left e _)
  exact sub_eq_iff_eq_add.mp (Q.green_unique v g h hb hx)

variable [AddCommGroup A] {P : A → I → K}

theorem QuarticLift.rigid_adjust (h : Q.represents P) :
    ∃ c : K, c ≠ 0 ∧ (Q.adjust c).rigid P := by
  obtain ⟨b,hb,he⟩ := h.2.2 0
  rw [smul_zero] at he
  refine ⟨b⁻¹,inv_ne_zero hb,⟨h.1,fun x => Q.adjust_certified (inv_ne_zero hb) (h.2.1 x),
    fun x => ?_⟩,by rw [Q.adjust_step,he,inv_smul_smul₀ hb]⟩
  obtain ⟨u,hu,he'⟩ := h.2.2 x
  exact ⟨_,mul_ne_zero (inv_ne_zero hb) hu,by rw [Q.adjust_step,he',smul_smul]⟩

end
end Bogomolov
