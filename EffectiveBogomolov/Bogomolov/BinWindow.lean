import Bogomolov.ArithLeading
import Bogomolov.ArithGridSection

/-! Binomial upper and lower estimates for spaces of sections after
successive subtractions of a hyperplane. -/
namespace Bogomolov
open Filter
noncomputable section

def binWindow (d m n : ℕ) : ℤ :=
  if n ≤ m then ((m-n+d).choose d : ℤ) else 0

theorem binWindow_step (d m n : ℕ) :
    binWindow (d+1) m n = binWindow (d+1) m (n+1) + binWindow d m n := by
  rcases lt_trichotomy n m with h | h | h
  · simp only [binWindow,ite_eq_left h.le,ite_eq_left (show n+1 ≤ m from h)]
    rw [show m-n+(d+1) = (m-n+d)+1 by omega,Nat.choose_succ_succ,
      show m-(n+1)+(d+1) = m-n+d by omega,Nat.cast_add,add_comm]
  · subst m
    simp [binWindow]
  · simp [binWindow,h.not_ge,show ¬n+1 ≤ m by omega]

theorem binWindow_upper {f : ℕ → ℤ} {a : ℤ} {d m : ℕ}
    (hz : ∀ᶠ n in atTop, f n = 0)
    (h : ∀ n, f n ≤ f (n+1) + a * binWindow d m n) (n : ℕ) :
    f n ≤ a * binWindow (d+1) m n := by
  have hb (k : ℕ) : f n - a * binWindow (d+1) m n ≤
      f (n+k) - a * binWindow (d+1) m (n+k) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine ih.trans ?_
      rw [binWindow_step d m (n+k),mul_add,← Nat.add_assoc n k 1]
      linarith [h (n+k)]
  obtain ⟨k,hk⟩ := eventually_atTop.mp hz
  have hr := hb (k+m+1)
  rw [hk (n+(k+m+1)) (by omega),show binWindow (d+1) m (n+(k+m+1)) = 0 by
    simp [binWindow,show ¬n+(k+m+1) ≤ m by omega],mul_zero,sub_zero] at hr
  exact sub_nonpos.mp hr

theorem binWindow_lower {f : ℕ → ℤ} {a : ℤ} {d m : ℕ}
    (h : ∀ n, f n ≤ f (n+1) + a * binWindow d m n) (n : ℕ) :
    f 0 - a * binWindow (d+1) m 0 + a * binWindow (d+1) m n ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binWindow_step d m n,mul_add] at ih
    linarith [h n]

theorem one_higher_pos {f : ℕ → ℤ} (h : ∀ᶠ n in atTop, 0 < f (n+1) - f n) (z : ℤ) :
    ∀ᶠ n in atTop, z < f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hle (n : ℕ) (hn : N ≤ n) : f N + n ≤ f n + N := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hN _ hn
      omega
  filter_upwards [eventually_ge_atTop (N+(z-f N).toNat+1)] with n hn
  have := hle n (by omega)
  omega

theorem top_diff_pos {f : ℕ → ℤ} {d : ℕ} (h : ∀ᶠ n in atTop, 0 < diff d f n) :
    ∀ᶠ n in atTop, 0 < f n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    apply one_higher_pos
    simpa only [diff_succ] using h

theorem diff_unbounded {f : ℕ → ℤ} {d : ℕ} (h : ∀ᶠ n in atTop, 0 < diff (d+1) f n)
    (z : ℤ) : ∀ᶠ n in atTop, z < f n := by
  apply one_higher_pos
  apply top_diff_pos (d := d)
  filter_upwards [h] with n hn
  rw [diff_sub,diff_shift]
  rwa [diff_succ] at hn

theorem gridRow_diff (H : Grid → ℤ) (s n d : ℕ) :
    diff d (fun m => H (s,m)) n = mixedDiff H 0 d (s,n) := by
  change _ = gridDiff gridY d H (s,n)
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [diff_succ,gridDiff_succ,ih,ih];rfl

theorem gridColumn_diff (H : Grid → ℤ) (s n d : ℕ) :
    diff d (fun m => H (m,s)) n = mixedDiff H d 0 (n,s) := by
  change _ = gridDiff gridX d H (n,s)
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [diff_succ,gridDiff_succ,ih,ih];rfl

end
end Bogomolov

