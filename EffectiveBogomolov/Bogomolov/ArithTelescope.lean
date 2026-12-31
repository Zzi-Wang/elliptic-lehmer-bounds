import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation of a short-step index inequality on a square of
indices. Boundary terms in the degree defect involve only first
differences and are uniform in the size of the square. -/
namespace Bogomolov
open Finset
noncomputable section

def arithSquareSum (N : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, f (i+j)

theorem arith_square_linear (N : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    arithSquareSum N (fun i => a*f i+b) = a*arithSquareSum N f + N^2*b := by
  simp only [arithSquareSum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  ring

theorem arith_second_difference (N : ℕ) (f : ℕ → ℝ) :
    arithSquareSum N (fun i => f (i+2) + f i - 2*f (i+1)) =
      f (2*N) + f 0 - 2*f N := by
  have h (i : ℕ) : (∑ j ∈ range N, (f (i+j+2) + f (i+j) - 2*f (i+j+1))) =
      (f (i+N+1) - f (i+N)) - (f (i+1)-f i) := by
    have h₀ := Finset.sum_range_sub (fun j => f (i+j+1) - f (i+j)) N
    simp only [Nat.add_zero] at h₀
    exact (sum_congr rfl (fun j _ => by rw [← Nat.add_assoc i j];ring)).trans h₀
  unfold arithSquareSum
  simp_rw [h]
  rw [sum_sub_distrib]
  have h₁ := Finset.sum_range_sub (fun i => f (i+N)) N
  simp only [show ∀ i, i+1+N=i+N+1 by intros;omega,Nat.zero_add] at h₁
  rw [h₁,sum_range_sub,two_mul]
  ring

theorem arith_first_difference (N : ℕ) (f : ℕ → ℝ) :
    arithSquareSum N (fun i => f (i+2) - f i) =
      ∑ i ∈ range N, ((f (i+N+1) + f (i+N)) - (f (i+1)+f i)) := by
  unfold arithSquareSum
  apply sum_congr rfl
  intro i _
  have h₀ := Finset.sum_range_sub (fun j => f (i+j+1)+f (i+j)) N
  simp only [Nat.add_zero] at h₀
  exact (sum_congr rfl (fun j _ => by rw [← Nat.add_assoc i j];ring)).trans h₀

theorem arith_first_bound (N : ℕ) (f : ℕ → ℝ) {L : ℝ}
    (h : ∀ i ≤ 2*N, 0 ≤ f i ∧ f i ≤ 2*N*L) :
    |arithSquareSum N (fun i => f (i+2)-f i)| ≤ 4*(N:ℝ)^2 * L := by
  rw [arith_first_difference]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h₀ : ∀ i ∈ range N, |(f (i+N+1) + f (i+N)) - (f (i+1)+f i)| ≤ 4*N*L := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨h₁,h₁'⟩ := h i (by omega)
    obtain ⟨h₂,h₂'⟩ := h (i+1) (by omega)
    obtain ⟨h₃,h₃'⟩ := h (i+N) (by omega)
    obtain ⟨h₄,h₄'⟩ := h (i+N+1) (by omega)
    rw [abs_le]
    constructor <;> linarith
  apply (Finset.sum_le_sum h₀).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem arith_index_telescope {N : ℕ} {f g : ℕ → ℝ} {L e W I B T : ℝ}
    (hn : 0 < N) (hg : ∀ i ≤ 2*N, 0 ≤ g i ∧ g i ≤ 2*N*L)
    (he : 2*f (2*N) + 2*f 0 - 4*f N = 4*(N:ℝ)^2*I)
    (h : ∀ i, i+2 ≤ 2*N →
      2*f (i+2)+2*f i-4*f (i+1)+4*T ≤
        B+4*e*(g (i+2)-g i)+8*|e| * W) :
    I+T ≤ B/4 + |e| * (4*L+2*W) := by
  have h₁ : arithSquareSum N (fun i => 2*(f (i+2)+f i-2*f (i+1))+4*T) ≤
      arithSquareSum N (fun i => 4*e*(g (i+2)-g i)+(B+8*|e| * W)) := by
    unfold arithSquareSum
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [mem_range] at hi hj
    linarith only [h (i+j) (by omega)]
  rw [arith_square_linear,arith_square_linear,arith_second_difference] at h₁
  have h₂ : e*arithSquareSum N (fun i => g (i+2)-g i) ≤ |e| * (4*(N:ℝ)^2*L) :=
    (le_abs_self (e*arithSquareSum N (fun i => g (i+2)-g i))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (arith_first_bound N g hg) (abs_nonneg e))
  apply le_of_mul_le_mul_left _ (show 0 < 4*(N:ℝ)^2 by positivity)
  linarith

end
end Bogomolov
