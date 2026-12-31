import Bogomolov.ArithGridOrder
import Bogomolov.ArithLeading

/-! Expansion of a top directional finite difference by its mixed
coefficients. No a priori bivariate polynomial formula is used. -/
namespace Bogomolov
open Filter Function Finset
noncomputable section

def gridLead (H : Grid → ℤ) (n : ℕ) (d : Grid) : ℤ :=
  ∑ i ∈ range (n+1), (n.choose i:ℤ) * d.1^i * d.2^(n-i) * mixedLead H i (n-i)

theorem staircase_sum_identity {R : Type*} [AddCommMonoid R]
    (A B C : ℕ → R) (n : ℕ) (h₀ : C 0 = B 0) (h₁ : C (n+1) = A n)
    (h : ∀ i < n, C (i+1) = A i + B (i+1)) :
    (∑ i ∈ range (n+1+1), C i) = (∑ i ∈ range (n+1), A i) + ∑ i ∈ range (n+1), B i := by
  rw [sum_range_succ C,sum_range_succ' C,h₀,h₁,sum_range_succ A,sum_range_succ' B,
    sum_congr rfl (fun i hi => h i (mem_range.mp hi)),sum_add_distrib]
  ac_rfl

theorem gridLead_succ (H : Grid → ℤ) (n : ℕ) (d : Grid) :
    gridLead H (n+1) d =
      d.1 * gridLead (fwdDiff gridX H) n d + d.2 * gridLead (fwdDiff gridY H) n d := by
  unfold gridLead mixedLead
  rw [mul_sum,mul_sum]
  apply staircase_sum_identity _ _ _ n
  · rw [mixedDiff_right,Nat.choose_zero_right,Nat.choose_zero_right]
    simp only [Nat.sub_zero,pow_succ]
    ring
  · rw [mixedDiff_left,Nat.choose_self,Nat.choose_self,Nat.sub_self,Nat.sub_self,pow_succ]
    ring
  · intro i hi
    rw [mixedDiff_left,mixedDiff_right,Nat.choose_succ_succ,Nat.cast_add,
      Nat.succ_sub_succ_eq_sub,show n-(i+1)+1 = n-i by omega,
      pow_succ,show (d.2:ℤ)^(n-i) = (d.2:ℤ)^(n-(i+1))*d.2 by
        rw [← pow_succ,show n-(i+1)+1 = n-i by omega]]
    ring

variable {H : Grid → ℤ} {n : ℕ}

theorem GridOrder.direction (h : GridOrder H (n+1)) (d : Grid) :
    ∀ᶠ k in atTop, gridDiff d n H k = gridLead H n d := by
  induction n generalizing H with
  | zero =>
    have h' := h.top (i := 0) (j := 0) rfl
    rw [show gridLead H 0 d = mixedLead H 0 0 by simp [gridLead]]
    exact h'
  | succ n ih =>
    have h₁ : ∀ᶠ k in atTop, fwdDiff gridX (gridDiff d n H) k =
        gridLead (fwdDiff gridX H) n d := by
      rw [show fwdDiff gridX (gridDiff d n H) = gridDiff d n (fwdDiff gridX H) from
        (grid_commute gridX d).iterate_right n H]
      exact ih h.left
    have h₂ : ∀ᶠ k in atTop, fwdDiff gridY (gridDiff d n H) k =
        gridLead (fwdDiff gridY H) n d := by
      rw [show fwdDiff gridY (gridDiff d n H) = gridDiff d n (fwdDiff gridY H) from
        (grid_commute gridY d).iterate_right n H]
      exact ih h.right
    rw [gridLead_succ]
    change ∀ᶠ k in atTop, ((fwdDiff d)^[n+1] H) k = _
    rw [iterate_succ_apply']
    exact grid_axis h₁ h₂ d

def gridRay (d : Grid) (m : ℕ) : Grid := (d.1*m,d.2*m)

theorem gridRay_diff (H : Grid → ℤ) (d : Grid) (n m : ℕ) :
    diff n (H ∘ gridRay d) m = gridDiff d n H (gridRay d m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [diff_succ,ih,ih,gridDiff_succ]
    have he : gridRay d (m+1) = gridRay d m + d :=
      Prod.ext (Nat.mul_succ _ _) (Nat.mul_succ _ _)
    rw [he]

theorem gridRay_tendsto {d : Grid} (h₁ : 0 < d.1) (h₂ : 0 < d.2) :
    Tendsto (gridRay d) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k.1,eventually_ge_atTop k.2] with m hm hn
  exact ⟨hm.trans (Nat.le_mul_of_pos_left _ h₁),hn.trans (Nat.le_mul_of_pos_left _ h₂)⟩

theorem GridOrder.ray (h : GridOrder H (n+1)) {d : Grid} (h₁ : 0 < d.1) (h₂ : 0 < d.2) :
    ∀ᶠ m in atTop, diff n (H ∘ gridRay d) m = gridLead H n d := by
  simp_rw [gridRay_diff]
  exact (gridRay_tendsto h₁ h₂).eventually (h.direction d)

end
end Bogomolov
