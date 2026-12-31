import Bogomolov.MetricStages
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth archimedean approximations by pullbacks of the Fubini--Study
metric. The two different coordinate norms give exactly the same limit
with a uniform, explicit geometric error bound. -/

open MvPolynomial Filter Topology
open scoped ContDiff
namespace Bogomolov
noncomputable section
variable {I K : Type*} [Fintype I] [Field K] {m : ℕ}

def euclideanLog (v : AbsoluteValue K ℝ) (x : I → K) :=
  Real.log (∑ i, v (x i)^2) / 2

theorem coordNorm_sq_le (v : AbsoluteValue K ℝ) {x : I → K} (hx : x ≠ 0) :
    coordNorm v x ^ 2 ≤ ∑ i, v (x i)^2 := by
  have : Nonempty I := (Function.ne_iff.mp hx).nonempty
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  unfold coordNorm
  rw [← hi]
  exact Finset.single_le_sum (f := fun j => v (x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem euclideanLog_error (v : AbsoluteValue K ℝ) {x : I → K} (hx : x ≠ 0) :
    |euclideanLog v x - coordLog v x| ≤ Real.log (Fintype.card I) / 2 := by
  have : Nonempty I := (Function.ne_iff.mp hx).nonempty
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have h := pow_pos (coordNorm_pos v hx) 2
  have hl := coordNorm_sq_le v hx
  have hu : ∑ i, v (x i)^2 ≤ (Fintype.card I:ℝ) * coordNorm v x ^ 2 := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => v (x i)^2)
      (coordNorm v x ^ 2) (fun i _ =>
        pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup_of_le i le_rfl) _)
  have h1 := Real.log_le_log h hl
  have h2 := Real.log_le_log (h.trans_le hl) hu
  rw [Real.log_mul hn.ne' h.ne',Real.log_pow] at h2
  rw [Real.log_pow] at h1
  norm_num at h1 h2
  unfold euclideanLog coordLog
  rw [abs_of_nonneg (by linarith)]
  linarith

def QuarticLift.smoothStage (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)
    (n : ℕ) (x : I → K) := (1/4:ℝ)^n * euclideanLog v (Q.step^[n] x)

theorem QuarticLift.smoothStage_error (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)
    {x : I → K} (hx : Q.valid x) (n : ℕ) :
    |Q.smoothStage v n x - Q.green v x| ≤
      (Real.log (Fintype.card I)/2 + Real.log (Q.factor v)/3) * (1/4)^n := by
  refine (abs_sub_le _ (Q.stage v x n) _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (Q.green_error v hx n)
  rw [QuarticLift.smoothStage,QuarticLift.stage,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (1/4:ℝ)^n),mul_comm]
  exact mul_le_mul_of_nonneg_right (euclideanLog_error v (Q.valid_iterate hx n).1)
    (by positivity)

theorem QuarticLift.smoothStage_uniform (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ) :
    TendstoUniformlyOn (Q.smoothStage v) (Q.green v) atTop {x | Q.valid x} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C := Real.log (Fintype.card I)/2 + Real.log (Q.factor v)/3
  have h : Tendsto (fun n : ℕ => C * (1/4)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul C
  filter_upwards [h.eventually_lt_const hε] with n hn
  intro x hx
  rw [dist_comm,Real.dist_eq]
  exact (Q.smoothStage_error v hx n).trans_lt hn

theorem metric_polynomial_smooth (p : MvPolynomial I ℂ) :
    ContDiff ℂ ∞ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const (𝕜 := ℂ) (c := a) (E := I → ℂ) (n := ∞))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,eval_X] using hp.mul (contDiff_apply ℂ (fun _ : I => ℂ) i)

theorem QuarticLift.smoothStage_contDiff (Q : QuarticLift I ℂ m)
    {x : I → ℂ} (hx : Q.valid x) (n : ℕ) :
    ContDiffAt ℝ ∞ (Q.smoothStage (NormedField.toAbsoluteValue ℂ) n) x := by
  let f (z : I → ℂ) := ∑ i, ‖(Q.step^[n] z) i‖ ^ 2
  have hf : ContDiff ℝ ∞ f := by
    apply ContDiff.sum
    intro i _
    simp_rw [← Q.iterForms_eval]
    exact ((metric_polynomial_smooth (Q.iterForms n i)).restrict_scalars ℝ).norm_sq ℂ
  have hp : 0 < f x :=
    (pow_pos (coordNorm_pos (NormedField.toAbsoluteValue ℂ)
      (Q.valid_iterate hx n).1) 2).trans_le (coordNorm_sq_le _ (Q.valid_iterate hx n).1)
  exact contDiffAt_const.mul ((hf.contDiffAt.log hp.ne').div_const _)

variable {A F : Type*} [AddCommGroup A] [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {E : IntermediateField ℚ F} (D : ProjectiveMetricModel P E m)

theorem ProjectiveMetricModel.archimedean_approximation (σ : E →+* ℂ) :
    let Q := D.lift.map σ
    let w := NormedField.toAbsoluteValue ℂ
    (∀ n, ∀ x ∈ D.cone σ, ContDiffAt ℝ ∞ (Q.smoothStage w n) x) ∧
    TendstoUniformlyOn (Q.smoothStage w) (Q.green w) atTop (D.cone σ) :=
  ⟨fun n _ hx => (D.lift.map σ).smoothStage_contDiff (D.valid σ hx) n,
    ((D.lift.map σ).smoothStage_uniform _).mono fun _ hx => D.valid σ hx⟩

end
end Bogomolov
