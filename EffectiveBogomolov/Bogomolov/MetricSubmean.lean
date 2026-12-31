import Bogomolov.MetricJensen

/-! Plurisubharmonicity in the analytic-disc formulation: the canonical
local potential has the submean property on every holomorphic disc in
the nonzero affine cone. -/

open Filter Metric Real Topology MvPolynomial
namespace Bogomolov
noncomputable section

variable {I : Type*} [Fintype I] {m : ℕ} {c : ℂ} {R : ℝ}
    {z : ℂ → I → ℂ} (Q : QuarticLift I ℂ m)

omit [Fintype I] in
theorem metric_disc_polynomial (hp : ∀ i,
    AnalyticOnNhd ℂ (fun a => z a i) (closedBall c |R|)) (p : MvPolynomial I ℂ) :
    AnalyticOnNhd ℂ (fun a => eval (z a) p) (closedBall c |R|) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticOnNhd_const
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p i h => simp only [map_mul,eval_X]; exact h.mul (hp i)

theorem QuarticLift.stage_submean (hp : ∀ i,
    AnalyticOnNhd ℂ (fun a => z a i) (closedBall c |R|)) (hR : 0 < R)
    (hn : ∀ a ∈ closedBall c |R|, Q.valid (z a)) (n : ℕ) :
    Q.stage complexValue (z c) n ≤
      circleAverage (fun a => Q.stage complexValue (z a) n) c R := by
  let y (a : ℂ) := Q.step^[n] (z a)
  have hy (i : I) : AnalyticOnNhd ℂ (fun a => y a i) (closedBall c |R|) := by
    unfold y
    simp_rw [← Q.iterForms_eval]
    exact metric_disc_polynomial hp (Q.iterForms n i)
  have h := coordLog_submean hy hR (fun a ha => (Q.valid_iterate (hn a ha) n).1)
  have he := circleAverage_fun_smul (c := c) (R := R)
    (a := (1/4:ℝ)^n) (f := fun a => coordLog complexValue (y a))
  simp only [smul_eq_mul] at he
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/4:ℝ)^n)).trans_eq he.symm

theorem QuarticLift.green_submean (hp : ∀ i,
    AnalyticOnNhd ℂ (fun a => z a i) (closedBall c |R|)) (hR : 0 < R)
    (hn : ∀ a ∈ closedBall c |R|, Q.valid (z a)) :
    Q.green complexValue (z c) ≤ circleAverage (fun a => Q.green complexValue (z a)) c R := by
  have hz : ContinuousOn z (closedBall c |R|) :=
    continuousOn_pi.mpr fun j => (hp j).continuousOn
  have hi (f : (I → ℂ) → ℝ) (hf : ContinuousOn f {x | Q.valid x}) :
      CircleIntegrable (fun a => f (z a)) c R :=
    ContinuousOn.circleIntegrable hR.le ((hf.comp hz hn).mono
      (by rw [abs_of_pos hR]; exact sphere_subset_closedBall))
  let g (a : ℂ) := Q.green complexValue (z a)
  have hg : CircleIntegrable g c R :=
    hi _ (Q.green_continuous complexValue continuous_norm)
  let E (n : ℕ) := Real.log (Q.factor complexValue) / 3 * (1/4)^n
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul
        (Real.log (Q.factor complexValue)/3)
  have hl : Tendsto (fun n => circleAverage g c R + E n) atTop (𝓝 (circleAverage g c R)) := by
    simpa using hE.const_add (circleAverage g c R)
  apply le_of_tendsto_of_tendsto' (Q.green_limit complexValue (hn c (by simp))) hl
  intro n
  apply (Q.stage_submean hp hR hn n).trans
  have hc := circleIntegrable_const (E n) c R
  have hb : circleAverage (fun a => Q.stage complexValue (z a) n) c R ≤
      circleAverage (fun a => g a + E n) c R := by
    refine circleAverage_mono (hi _ (Q.stage_continuous complexValue continuous_norm n))
      (hg.add hc) ?_
    intro a ha
    exact sub_le_iff_le_add'.mp
      (le_trans (le_abs_self _) (Q.green_error complexValue (hn a (sphere_subset_closedBall ha)) n))
  rw [circleAverage_fun_add hg hc,circleAverage_const] at hb
  exact hb

variable {A F : Type*} [AddCommGroup A] [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {E : IntermediateField ℚ F} (D : ProjectiveMetricModel P E m)

theorem ProjectiveMetricModel.green_submean (σ : E →+* ℂ)
    (hp : ∀ i, AnalyticOnNhd ℂ (fun a => z a i) (closedBall c |R|)) (hR : 0 < R)
    (hn : ∀ a ∈ closedBall c |R|, z a ∈ D.cone σ) :
    (D.lift.map σ).green complexValue (z c) ≤
      circleAverage (fun a => (D.lift.map σ).green complexValue (z a)) c R :=
  (D.lift.map σ).green_submean hp hR fun a ha => D.valid σ (hn a ha)

end
end Bogomolov
