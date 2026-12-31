import Bogomolov.ArithMeanDilation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Leading coefficients from finite differences as actual limits.
The proof uses two integer polynomial comparisons and works in
dimension zero as well. -/
namespace Bogomolov
open Filter Topology
noncomputable section

theorem arith_monomial_leading (r : ℕ) :
    ∀ᶠ n in atTop, diff r (fun k => (k:ℤ)^r) n = (r.factorial:ℤ) := by
  induction r with
  | zero => exact Eventually.of_forall fun _ => by simp [diff_zero]
  | succ r ih =>
    have h : ∀ᶠ n in atTop, diff 1 (fun k => (k:ℤ)) n = 1 :=
      Eventually.of_forall fun n => by rw [diff_succ,diff_zero];simp
    have he := arith_diff_product ih h
    rw [Nat.choose_succ_self_right,mul_one] at he
    rw [Nat.factorial_succ,Nat.cast_mul]
    simp_rw [pow_succ]
    exact he

theorem arith_leading_sandwich {f : ℕ → ℤ} {r : ℕ} {a : ℤ}
    (h : ∀ᶠ n in atTop, diff r f n = a) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (m*a-1) * (n:ℤ)^r < (m:ℤ)*r.factorial * f n ∧
      (m:ℤ)*r.factorial * f n < ((m:ℤ)*a+1)*(n:ℤ)^r := by
  let g (n : ℕ) := (n:ℤ)^r
  have h₁ : ∀ᶠ n in atTop, 0 < diff r (fun x => (m:ℤ)*r.factorial * f x -
      (m*a-1)*g x) n := by
    filter_upwards [h,arith_monomial_leading r] with n hn h₀
    unfold g
    rw [diff_sub,arith_diff_scale,arith_diff_scale,hn,h₀]
    linarith [show (0:ℤ) < r.factorial by positivity]
  have h₂ : ∀ᶠ n in atTop, 0 < diff r (fun x => ((m:ℤ)*a+1)*g x -
      (m:ℤ)*r.factorial*f x) n := by
    filter_upwards [h,arith_monomial_leading r] with n hn h₀
    unfold g
    rw [diff_sub,arith_diff_scale,arith_diff_scale,hn,h₀]
    linarith [show (0:ℤ) < r.factorial by positivity]
  filter_upwards [arith_pos_descend h₁,arith_pos_descend h₂] with n hn hn'
  exact ⟨sub_pos.mp hn,sub_pos.mp hn'⟩

theorem arith_numerical_asymptotic {f : ℕ → ℤ} {r : ℕ} {a : ℤ}
    (h : ∀ᶠ n in atTop, diff r f n = a) :
    Tendsto (fun n : ℕ => (f n:ℝ) / (n:ℝ)^r) atTop (𝓝 ((a:ℝ)/r.factorial)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(ε*r.factorial))
  have hm₀ : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have h₁ := (div_lt_iff₀ (by positivity : 0 < ε*r.factorial)).mp hm
  filter_upwards [arith_leading_sandwich h m,eventually_gt_atTop 0] with n he hn
  have h₂ : ((m:ℝ)*a-1) * (n:ℝ)^r < (m:ℝ)*r.factorial * (f n:ℝ) := by exact_mod_cast he.1
  have h₃ : (m:ℝ)*r.factorial * (f n:ℝ) < ((m:ℝ)*a+1)*(n:ℝ)^r := by exact_mod_cast he.2
  have h₄ := mul_lt_mul_of_pos_right h₁ (show 0 < (n:ℝ)^r by positivity)
  rw [Real.dist_eq,abs_lt]
  constructor
  · field_simp
    apply lt_of_mul_lt_mul_left _ hm₀.le
    linarith
  · field_simp
    apply lt_of_mul_lt_mul_left _ hm₀.le
    linarith

end
end Bogomolov
