import Bogomolov.ArithLineGreen
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! At an infinite place the local Green value at radius exp t really
is the circle integral, also when the point lies on that circle. -/
namespace Bogomolov
open Real MeasureTheory Metric NumberField
noncomputable section

theorem circle_line_log (a : ℂ) (t : ℝ) :
    circleAverage (fun z => log ‖z-a‖) 0 (exp t) = log (max (exp t) ‖a‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (exp_pos _).ne',
    zero_sub,norm_neg,posLog_eq_log_max_one (by positivity),
    ← Real.log_mul (exp_pos _).ne' (by positivity),
    mul_max_of_nonneg _ _ (exp_pos _).le,mul_one,mul_inv_cancel_left₀ (exp_pos _).ne']

theorem log_max_exp (t s : ℝ) :
    log (max (exp t) (exp s)) = max t s := by
  rcases le_total t s with h|h
  · rw [max_eq_right h,max_eq_right (exp_le_exp.mpr h),log_exp]
  · rw [max_eq_left h,max_eq_left (exp_le_exp.mpr h),log_exp]

variable {K : Type*} [Field K] (v : InfinitePlace K)

def archLineLog (p : Option K) (z : ℂ) :=
  match p with
  | none => 0
  | some a => log ‖z-v.embedding a‖

def archLineGreen (p : Option K) (z : ℂ) :=
  lineModulus v.val p 0 + log (max ‖z‖ 1) - archLineLog v p z

theorem archLineLog_circle (p : Option K) (t : ℝ) :
    circleAverage (archLineLog v p) 0 (exp t) = lineModulus v.val p t := by
  cases p with
  | none => exact circleAverage_const 0 _ _
  | some a =>
    change circleAverage (fun z => log ‖z-v.embedding a‖) _ _ = _
    rw [circle_line_log,v.norm_embedding_eq]
    rfl

theorem archLineLog_integrable (p : Option K) (t : ℝ) :
    CircleIntegrable (archLineLog v p) 0 (exp t) := by
  cases p with
  | none => exact circleIntegrable_const 0 _ _
  | some a =>
    exact MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - v.embedding a)
      (fun _ _ => by fun_prop)

theorem archLineGreen_circle (p : Option K) (t : ℝ) :
    circleAverage (archLineGreen v p) 0 (exp t) = lineGreenMean v.val p t := by
  let c := lineModulus v.val p 0 + max t 0
  calc
    _ = circleAverage ((fun _ => c) - archLineLog v p) 0 (exp t) := by
      apply circleAverage_congr_sphere
      intro z hz
      rw [mem_sphere_iff_norm,sub_zero,abs_of_pos (exp_pos t)] at hz
      change lineModulus v.val p 0 + log (max ‖z‖ 1) - archLineLog v p z = c - archLineLog v p z
      have he := log_max_exp t 0
      rw [exp_zero] at he
      rw [hz,he]
    _ = _ := by
      rw [circleAverage_sub (circleIntegrable_const _ _ _) (archLineLog_integrable v p t),
        circleAverage_const,archLineLog_circle]
      rfl

end
end Bogomolov
