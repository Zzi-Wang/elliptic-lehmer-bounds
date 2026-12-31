import Bogomolov.ArithGrid

/-! Total mixed order and the top differences of a bivariate
numerical polynomial. These definitions use the quadrant filter. -/
namespace Bogomolov
open Filter Function
noncomputable section

def gridX : Grid := (1,0)
def gridY : Grid := (0,1)

def mixedDiff (H : Grid → ℤ) (i j : ℕ) := gridDiff gridX i (gridDiff gridY j H)

def GridOrder (H : Grid → ℤ) (n : ℕ) :=
  ∀ i j : ℕ, i+j = n → ∀ᶠ k in atTop, mixedDiff H i j k = 0

open scoped Classical in
def gridValue (H : Grid → ℤ) :=
  if h : ∃ a : ℤ, ∀ᶠ k in atTop, H k = a then h.choose else 0

def mixedLead (H : Grid → ℤ) (i j : ℕ) := gridValue (mixedDiff H i j)

variable {H G : Grid → ℤ} {m n : ℕ}

theorem grid_commute (d e : Grid) :
    Function.Commute (fwdDiff d : (Grid → ℤ) → Grid → ℤ) (fwdDiff e) := by
  intro H
  funext k
  unfold fwdDiff
  rw [add_right_comm k d e]
  ring

theorem gridDiff_swap (d e : Grid) (m n : ℕ) (H : Grid → ℤ) :
    gridDiff d m (gridDiff e n H) = gridDiff e n (gridDiff d m H) :=
  (grid_commute d e).iterate_iterate m n H

theorem gridDiff_congr (h : H =ᶠ[atTop] G) (d : Grid) (n : ℕ) :
    gridDiff d n H =ᶠ[atTop] gridDiff d n G := by
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [ih,(grid_shift d).eventually ih] with k hk hk'
    rw [gridDiff_succ,gridDiff_succ,hk,hk']

theorem gridDiff_zero (d : Grid) (n : ℕ) :
    gridDiff d n (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [gridDiff_succ,ih,sub_self]

theorem mixedDiff_left (H : Grid → ℤ) (i j : ℕ) :
    mixedDiff (fwdDiff gridX H) i j = mixedDiff H (i+1) j := by
  rw [mixedDiff,mixedDiff,show fwdDiff gridX H = gridDiff gridX 1 H from rfl,
    gridDiff_swap gridY gridX]
  exact (iterate_add_apply _ _ _ _).symm

theorem mixedDiff_right (H : Grid → ℤ) (i j : ℕ) :
    mixedDiff (fwdDiff gridY H) i j = mixedDiff H i (j+1) := by
  unfold mixedDiff gridDiff
  rw [iterate_succ_apply]

theorem mixedDiff_succ_left (H : Grid → ℤ) (i j : ℕ) :
    mixedDiff H (i+1) j = fwdDiff gridX (mixedDiff H i j) :=
  iterate_succ_apply' _ _ _

theorem mixedDiff_succ_right (H : Grid → ℤ) (i j : ℕ) :
    mixedDiff H i (j+1) = fwdDiff gridY (mixedDiff H i j) := by
  rw [mixedDiff,mixedDiff,gridDiff_swap gridX gridY,gridDiff_swap gridX gridY]
  exact iterate_succ_apply' _ _ _


theorem gridOrder_exists (h : gridNumerical gridX H) (h' : gridNumerical gridY H) :
    ∃ n, GridOrder H n := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b,fun i j he => ?_⟩
  rcases le_or_gt a i with hi|hi
  · rw [mixedDiff,gridDiff_swap]
    have h₁ : gridDiff gridX i H =ᶠ[atTop] (fun _ => 0) := ha.mono hi
    have h₂ := gridDiff_congr h₁ gridY j
    rw [gridDiff_zero] at h₂
    exact h₂
  · have h₁ : gridDiff gridY j H =ᶠ[atTop] (fun _ => 0) := hb.mono (by omega)
    have h₂ := gridDiff_congr h₁ gridX i
    rw [gridDiff_zero] at h₂
    exact h₂

theorem GridOrder.succ (h : GridOrder H n) : GridOrder H (n+1) := by
  intro i j he
  cases i with
  | zero =>
    have hj : j = n+1 := by omega
    rw [hj,mixedDiff_succ_right]
    have ht := h 0 n (Nat.zero_add n)
    filter_upwards [ht,(grid_shift gridY).eventually ht] with k hk hk'
    rw [fwdDiff,hk,hk',sub_self]
  | succ i =>
    rw [mixedDiff_succ_left]
    have ht := h i j (by omega)
    filter_upwards [ht,(grid_shift gridX).eventually ht] with k hk hk'
    rw [fwdDiff,hk,hk',sub_self]

theorem GridOrder.left (h : GridOrder H (n+1)) : GridOrder (fwdDiff gridX H) n := by
  intro i j he
  rw [mixedDiff_left]
  exact h _ _ (by omega)

theorem GridOrder.right (h : GridOrder H (n+1)) : GridOrder (fwdDiff gridY H) n := by
  intro i j he
  rw [mixedDiff_right]
  exact h _ _ (by omega)


theorem grid_steps {a b : ℤ}
    (hx : ∀ᶠ k in atTop, fwdDiff gridX H k = a)
    (hy : ∀ᶠ k in atTop, fwdDiff gridY H k = b) :
    ∀ᶠ k in atTop, ∀ d : Grid, H (k+d) = H k + d.1*a + d.2*b := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hx.and hy)
  filter_upwards [eventually_ge_atTop M] with k hk
  have hstep (i j : ℕ) := hM (k+(i,j))
    (hk.trans (show k ≤ k+(i,j) from ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩))
  rintro ⟨i,j⟩
  induction i with
  | zero =>
    induction j with
    | zero => simp [show ((0,0):Grid) = 0 from rfl]
    | succ j ih =>
      have e := (hstep 0 j).2
      rw [fwdDiff,add_assoc,show ((0,j):Grid)+gridY = (0,j+1) by rfl] at e
      simp only [Nat.cast_succ] at ih ⊢
      linarith
  | succ i ih =>
    have e := (hstep i j).1
    rw [fwdDiff,add_assoc,show ((i,j):Grid)+gridX = (i+1,j) by rfl] at e
    simp only [Nat.cast_succ] at ih ⊢
    linarith

theorem grid_constant (hx : ∀ᶠ k in atTop, fwdDiff gridX H k = 0)
    (hy : ∀ᶠ k in atTop, fwdDiff gridY H k = 0) :
    ∀ᶠ k in atTop, H k = gridValue H := by
  obtain ⟨M,hM⟩ := (grid_steps hx hy).exists
  have h : ∃ c, ∀ᶠ k in atTop, H k = c := by
    refine ⟨H M,?_⟩
    filter_upwards [eventually_ge_atTop M] with k hk
    have he : M+(k-M) = k := Prod.ext (Nat.add_sub_of_le hk.1) (Nat.add_sub_of_le hk.2)
    simpa only [he,mul_zero,add_zero] using hM (k-M)
  rw [gridValue,dite_eq_left h]
  exact h.choose_spec

theorem GridOrder.top (h : GridOrder H (n+1)) {i j : ℕ} (he : i+j = n) :
    ∀ᶠ k in atTop, mixedDiff H i j k = mixedLead H i j := by
  apply grid_constant
  · rw [← mixedDiff_succ_left]
    exact h _ _ (by omega)
  · rw [← mixedDiff_succ_right]
    exact h _ _ (by omega)

theorem grid_axis {a b : ℤ}
    (hx : ∀ᶠ k in atTop, fwdDiff gridX H k = a)
    (hy : ∀ᶠ k in atTop, fwdDiff gridY H k = b) (d : Grid) :
    ∀ᶠ k in atTop, fwdDiff d H k = d.1*a + d.2*b := by
  filter_upwards [grid_steps hx hy] with k hk
  rw [fwdDiff,hk d]
  ring

end
end Bogomolov
