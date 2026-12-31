import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Negative Laplacians of finite weighted graphs over an ordered field.
The sign is chosen to agree with vertical intersection numbers. -/
namespace Bogomolov
open Finset Relation
noncomputable section
variable {I K : Type*} [Field K] [Fintype I]

def fibreLaplacian (w : I → I → K) : (I → K) →ₗ[K] (I → K) where
  toFun x i := ∑ j, w i j * (x j - x i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
    exact sum_congr rfl fun j _ => by ring

def fibrePair (w : I → I → K) (x y : I → K) : K := ∑ i, x i * fibreLaplacian w y i

variable {w : I → I → K}

theorem fibreLaplacian_apply (w : I → I → K) (x : I → K) (i : I) :
    fibreLaplacian w x i = ∑ j, w i j * (x j - x i) := rfl

theorem fibrePair_energy (hw : ∀ i j, w i j = w j i) (x y : I → K) :
    2 * fibrePair w x y = -∑ i, ∑ j, w i j * (x j-x i) * (y j-y i) := by
  let F (i j : I) := x i * (w i j * (y j-y i))
  have h : fibrePair w x y = ∑ i, ∑ j, F i j := by
    simp only [fibrePair,fibreLaplacian_apply,mul_sum,F]
  rw [two_mul,h]
  nth_rw 2 [sum_comm]
  rw [← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold F
  rw [hw j i]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

def FibreConnected (w : I → I → K) : Prop :=
  ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j

theorem fibrePair_symm (hw : ∀ i j, w i j = w j i) (x y : I → K) :
    fibrePair w x y = fibrePair w y x := by
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
  rw [fibrePair_energy hw,fibrePair_energy hw]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem fibreLaplacian_sum (hw : ∀ i j, w i j = w j i) (x : I → K) :
    ∑ i, fibreLaplacian w x i = 0 := by
  simpa [fibrePair,fibreLaplacian_apply] using fibrePair_symm hw (fun _ => 1) x

theorem fibrePair_nonpos (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (x : I → K) : fibrePair w x x ≤ 0 := by
  have h : 0 ≤ ∑ i, ∑ j, w i j * (x j-x i) * (x j-x i) := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      rw [mul_assoc]
      exact mul_nonneg (hn i j) (mul_self_nonneg _)
  linarith [fibrePair_energy hw x x]

theorem fibrePair_zero_on_edges (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) {x : I → K} (hx : fibrePair w x x = 0) {i j : I}
    (hij : 0 < w i j) : x i = x j := by
  have h := fibrePair_energy hw x x
  rw [hx,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at h
  have h₁ (i j : I) : 0 ≤ w i j * (x j-x i) * (x j-x i) := by
    rw [mul_assoc]
    exact mul_nonneg (hn i j) (mul_self_nonneg _)
  have h₂ := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => h₁ i j)).mp h i (mem_univ _)
  have h₃ := (sum_eq_zero_iff_of_nonneg (fun j _ => h₁ i j)).mp h₂ j (mem_univ _)
  rw [mul_assoc,mul_eq_zero,or_iff_right hij.ne',mul_self_eq_zero,sub_eq_zero] at h₃
  exact h₃.symm

theorem fibrePair_zero_iff (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (hc : FibreConnected w) (x : I → K) :
    fibrePair w x x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro hx i j
    induction hc i j with
    | refl => rfl
    | tail _ h ih => exact ih.trans (fibrePair_zero_on_edges hw hn hx h)
  · intro hx
    apply sum_eq_zero
    intro i _
    rw [fibreLaplacian_apply,show (∑ j, w i j * (x j-x i)) = 0 by
      exact sum_eq_zero fun j _ => by rw [hx i j,sub_self,mul_zero],mul_zero]

end
end Bogomolov
