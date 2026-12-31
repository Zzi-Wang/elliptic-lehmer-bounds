import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Summing a filtration inequality with a fixed step. Different
equations along a flag may have different degrees. -/
namespace Bogomolov
noncomputable section

theorem arith_power_increment {a b d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (he : b ≤ a+d) (k : ℕ) :
    b^(k+1) ≤ a^(k+1) + ((k:ℝ)+1)*d*b^k := by
  have hb := ha.trans hab
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ b (k+1),pow_succ a (k+1),Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_right ih hb
    have h₂ := mul_le_mul_of_nonneg_left he (pow_nonneg ha (k+1))
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (k+1)) hd
    rw [pow_succ b k] at h₁ h₃ ⊢
    linarith

theorem arith_shift_increment {j N d : ℕ} (k : ℕ) :
    ((j-N:ℕ):ℝ)^(k+1) ≤ ((j-d-N:ℕ):ℝ)^(k+1) +
      ((k:ℝ)+1)*d*((j-N:ℕ):ℝ)^k := by
  apply arith_power_increment (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  exact_mod_cast (show j-N ≤ j-d-N+d by omega)

theorem arith_flag_step {k N d m : ℕ} (hd : 0 < d)
    {V W : ℕ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hv : ∀ j, 0 ≤ V j)
    (hs : ∀ j ≥ N, W (j+d) + V j ≤ V (j+d))
    (hw : ∀ j ≥ N, ((j-N:ℕ):ℝ)^k * B ≤ k.factorial*m*W j) :
    ∀ j ≥ N+d, ((j-(N+d):ℕ):ℝ)^(k+1) * B ≤ (k+1).factorial*(m*d:ℕ)*V j := by
  suffices h : ∀ j ≥ N, ((j-(N+d):ℕ):ℝ)^(k+1) * B ≤ (k+1).factorial*(m*d:ℕ)*V j from
    fun j hj => h j (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases h : j < N+d
    · rw [Nat.sub_eq_zero_of_le h.le,Nat.cast_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
      exact mul_nonneg (by positivity) (hv _)
    have he := hs (j-d) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at he
    have h₁ := ih (j-d) (by omega) (by omega)
    have h₂ : ((j-(N+d):ℕ):ℝ)^k*B ≤ k.factorial*m*W j := by
      apply le_trans _ (hw j hj)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (by omega)) k) hb
    have h₃ := mul_le_mul_of_nonneg_right (arith_shift_increment (j := j) (N := N+d)
      (d := d) k) hb
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ((k:ℝ)+1)*d by positivity)
    have h₅ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((k+1).factorial:ℝ)*(m*d:ℕ) by positivity)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_mul] at h₁ h₅ ⊢
    linarith

end
end Bogomolov
