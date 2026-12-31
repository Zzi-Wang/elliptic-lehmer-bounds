import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Averaging a superadditive table along monotone lattice paths.
This controls all successive maxima, including the end points. -/
namespace Bogomolov
open Finset
noncomputable section

def arithMean (a : ℕ → ℝ) (m : ℕ) := (∑ i ∈ range (m+1), a i) / ((m:ℝ)+1)

theorem arithMean_mul (a : ℕ → ℝ) (m : ℕ) :
    ((m:ℝ)+1) * arithMean a m = ∑ i ∈ range (m+1), a i :=
  mul_div_cancel₀ _ (by positivity)

theorem arithMean_shift (a : ℕ → ℝ) (m : ℕ) :
    ((m:ℝ)+2) * arithMean a (m+1) =
      a 0 + ((m:ℝ)+1)*arithMean (fun i => a (i+1)) m := by
  rw [arithMean_mul,show (m:ℝ)+2 = ((m+1:ℕ):ℝ)+1 by push_cast;ring,
    arithMean_mul,sum_range_succ',add_comm]

theorem arithMean_const_le (x : ℝ) (a b : ℕ → ℝ) (m : ℕ)
    (h : ∀ i ≤ m, x + a i ≤ b i) :
    x + arithMean a m ≤ arithMean b m := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m+1)
  rw [mul_add,arithMean_mul,arithMean_mul]
  have he : ((m:ℝ)+1)*x = ∑ _i ∈ range (m+1), x := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  rw [he,← sum_add_distrib]
  exact sum_le_sum fun _ hi => h _ (Nat.le_of_lt_succ (mem_range.mp hi))

theorem arith_staircase (a b c : ℕ → ℝ) (m n : ℕ)
    (h : ∀ i ≤ m, ∀ j ≤ n, a i + b j ≤ c (i+j)) :
    arithMean a m + arithMean b n ≤ arithMean c (m+n) := by
  induction m generalizing a b c n with
  | zero =>
    rw [zero_add,show arithMean a 0 = a 0 by simp [arithMean]]
    exact arithMean_const_le _ _ _ _ fun j hj => by simpa using h 0 le_rfl j hj
  | succ m ih =>
    induction n generalizing b c with
    | zero =>
      rw [Nat.add_zero,show arithMean b 0 = b 0 by simp [arithMean],add_comm]
      exact arithMean_const_le _ _ _ _ fun i hi => by simpa [add_comm] using h i hi 0 le_rfl
    | succ n ib =>
      have ha := ih (fun i => a (i+1)) b (fun k => c (k+1)) (n+1)
        (fun i hi j hj => by
          simpa only [Nat.add_right_comm i 1 j] using h (i+1) (by omega) j hj)
      have hb := ib (fun j => b (j+1)) (fun k => c (k+1))
        (fun i hi j hj => h i hi (j+1) (by omega))
      have h₀ := h 0 (by omega) 0 (by omega)
      have h₁ := arithMean_shift a m
      have h₂ := arithMean_shift b n
      have h₃ := arithMean_shift c (m+n+1)
      rw [show m.succ+n.succ = m+n+1+1 by omega]
      rw [show m.succ+n = m+n+1 by omega] at hb
      push_cast at h₃
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m+n+3)
      linear_combination ((m:ℝ)+1) * ha + ((n:ℝ)+1) * hb + h₀ + h₁ + h₂ - h₃

end
end Bogomolov
