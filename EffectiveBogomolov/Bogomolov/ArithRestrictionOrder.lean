import Bogomolov.ArithGridSection

/-! Recovering the first mixed coefficient from one-sided control
of restricted ranks when the endpoint degree is known exactly. -/
namespace Bogomolov
open Filter
noncomputable section

variable {H G : Grid → ℤ} {r d : ℕ}

theorem gridDiff_sub (e : Grid) (n : ℕ) (H G : Grid → ℤ) :
    gridDiff e n (H-G) = gridDiff e n H - gridDiff e n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [gridDiff_succ,ih,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
      gridDiff_succ,gridDiff_succ]
    ring

theorem mixedDiff_sub (H G : Grid → ℤ) (i j : ℕ) :
    mixedDiff (H-G) i j = mixedDiff H i j - mixedDiff G i j := by
  rw [mixedDiff,mixedDiff,mixedDiff,gridDiff_sub,gridDiff_sub]

def rankRemainder (H G : Grid → ℤ) (d : ℕ) :=
  (fun k => H (k+(0,d))) - H - (fun k => G (k+(0,d)))

theorem rankRemainder_top (h : GridOrder H (r+2)) (g : GridOrder G (r+1))
    (d : ℕ) {i j : ℕ} (he : i+j = r) :
    ∀ᶠ k in atTop, mixedDiff (rankRemainder H G d) i j k =
      d * mixedLead H i (j+1) - mixedLead G i j := by
  have h₁ := h.top (i := i+1) (j := j) (by omega)
  have h₂ := h.top (i := i) (j := j+1) (by omega)
  rw [mixedDiff_succ_left] at h₁
  rw [mixedDiff_succ_right] at h₂
  filter_upwards [grid_steps h₁ h₂,(grid_shift (0,d)).eventually (g.top he)] with k hk hk'
  rw [rankRemainder,mixedDiff_sub,mixedDiff_sub,Pi.sub_apply,Pi.sub_apply,mixedDiff_shift,
    mixedDiff_shift,hk,hk']
  simp

theorem grid_section_right (H : Grid → ℤ) (r m n : ℕ) :
    diff r (fun i => H (m,i)) n = mixedDiff H 0 r (m,n) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [diff_succ,ih,ih,mixedDiff_succ_right,fwdDiff]
    rfl

theorem arith_restriction_lead (h : GridOrder H (r+1+2)) (g : GridOrder G (r+1+1))
    (he : mixedLead G 0 (r+1) = d * mixedLead H 0 (r+1+1))
    (hl : ∀ m n, G (m,n+d) ≤ H (m,n+d) - H (m,n)) :
    mixedLead G 1 r ≤ d * mixedLead H 1 (r+1) := by
  let T := rankRemainder H G d
  let a := d * mixedLead H 1 (r+1) - mixedLead G 1 r
  have hx : ∀ᶠ k in atTop, fwdDiff gridX (mixedDiff T 0 r) k = a := by
    rw [← mixedDiff_succ_left]
    exact rankRemainder_top h g d (by omega)
  have hy : ∀ᶠ k in atTop, fwdDiff gridY (mixedDiff T 0 r) k = 0 := by
    rw [← mixedDiff_succ_right]
    have hy' := rankRemainder_top h g d (i := 0) (j := r+1) (Nat.zero_add _)
    rw [he,sub_self] at hy'
    exact hy'
  obtain ⟨k,hk⟩ := (grid_steps hx hy).exists
  apply sub_nonneg.mp
  change 0 ≤ a
  by_contra! ha
  let m := (mixedDiff T 0 r k).toNat + 1
  have hm : mixedDiff T 0 r k + (m:ℤ)*a < 0 := by
    have ha' := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (Int.natCast_nonneg m)
    rw [mul_neg_one] at ha'
    omega
  apply diff_not_neg (fun j => T (k.1+m,j)) (fun j => sub_nonneg.mpr (hl _ _)) r
  filter_upwards [eventually_ge_atTop k.2] with n hn
  have h' := hk (m,n-k.2)
  rw [show k+(m,n-k.2) = (k.1+m,n) from Prod.ext rfl (Nat.add_sub_of_le hn),
    mul_zero,add_zero] at h'
  rw [grid_section_right,h']
  exact hm

end
end Bogomolov
