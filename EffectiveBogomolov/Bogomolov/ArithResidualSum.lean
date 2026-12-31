import Bogomolov.ArithLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The optimal sum of the residual dimension estimates on a surface.
A telescoping square supplies the factor one half. -/
namespace Bogomolov
open Filter Finset
noncomputable section

theorem arith_residual_step (x : ℤ) {d : ℤ} (hd : 0 ≤ d) :
    2*d * max 0 x ≤ max 0 (x+d)^2 - max 0 x ^ 2 := by
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (max 0 (x+d))]
  · rw [max_eq_right hx,max_eq_right (add_nonneg hx hd)]
    nlinarith [sq_nonneg d]

theorem arith_residual_sum (n : ℕ) {x d : ℤ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    2*d * (∑ k ∈ range n, max 0 (x - (n:ℤ)*d + k*d)) ≤ x^2 := by
  let a (k : ℕ) := max 0 (x - (n:ℤ)*d + k*d)^2
  rw [mul_sum]
  have h (k : ℕ) : 2*d * max 0 (x - (n:ℤ)*d + k*d) ≤ a (k+1) - a k := by
    unfold a
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact arith_residual_step _ hd
  apply (sum_le_sum (s := range n) fun k _ => h k).trans
  rw [sum_range_sub]
  have he : a n = x^2 := by simp [a,max_eq_right hx]
  rw [he]
  exact sub_le_self _ (sq_nonneg _)

theorem arith_residual_bound {a b c d : ℤ} {m n s : ℕ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ ∑ k ∈ range n, max 0
      (b*(m+(s:ℤ)) + c*(s+((k+1:ℕ):ℤ)) + d - (b*s + c*(n:ℤ) + d) + c)) :
    2*c*a ≤ (b*m + c*(s+2:ℤ))^2 := by
  let x : ℤ := b*m+c*(s+2:ℤ)
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c by positivity)).trans
  apply le_trans _ (arith_residual_sum n (x := x) (by unfold x;positivity) hc)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  unfold x
  push_cast
  ring

theorem arith_eventual_leading {f g : ℕ → ℤ} {a b : ℤ} {r : ℕ}
    (hf : ∀ᶠ n in atTop, diff r f n = a) (hg : ∀ᶠ n in atTop, diff r g n = b)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : a ≤ b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  by_contra! he
  apply diff_not_neg (fun n => g (n+N) - f (n+N))
    (fun n => sub_nonneg.mpr (hN _ (Nat.le_add_left _ _))) r
  filter_upwards [(tendsto_add_atTop_nat N).eventually hf,
    (tendsto_add_atTop_nat N).eventually hg] with n hn hn'
  rw [diff_sub,diff_shift,diff_shift,hn',hn]
  exact sub_neg.mpr he

theorem arith_surface_coeff {f : ℕ → ℤ} {a b c d : ℤ}
    (hf : ∀ᶠ m in atTop, diff 2 f m = a)
    (h : ∀ᶠ m in atTop, 2*c*f m ≤ (b*m+d)^2) : a*c ≤ b^2 := by
  have h₁ : ∀ᶠ m in atTop, diff 2 (fun n => 2*c*f n) m = 2*c*a :=
    hf.mono fun m hm => by rw [arith_diff_scale,hm]
  have h₂ : ∀ᶠ m in atTop, diff 2 (fun n : ℕ => (b*n+d)^2) m = 2*b^2 := by
    filter_upwards with m
    simp only [show (2:ℕ) = 1+1 from rfl,diff_succ,diff_zero,Nat.cast_succ]
    ring
  linarith [arith_eventual_leading h₁ h₂ h]

end
end Bogomolov
