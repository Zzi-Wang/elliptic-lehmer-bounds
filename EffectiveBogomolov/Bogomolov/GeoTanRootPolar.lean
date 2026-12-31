import Bogomolov.GeoTanProjectiveBertini
import Bogomolov.ArithSparseFlag
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Polarized monomials with roots of unity as coefficients. Their
number is independent of the degree, and their coefficient height is zero. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I F : Type*} [Field F] [CharZero F]

def geoUnity (F : Type*) [Field F] : Set F := {x | ∃ n : ℕ, 0 < n ∧ x ^ n = 1}

theorem geoUnity_infinite [IsAlgClosed F] : (geoUnity F).Infinite := by
  choose f hf using fun n : ℕ => HasEnoughRootsOfUnity.exists_isPrimitiveRoot F (n+1)
  have hi : Function.Injective f := by
    intro m n h
    exact Nat.succ.inj ((hf m).eq_orderOf.trans
      ((congrArg orderOf h).trans (hf n).eq_orderOf.symm))
  exact infinite_of_injective_forall_mem hi fun n => ⟨n+1,Nat.succ_pos _,(hf n).pow_eq_one⟩

theorem geoUnity_height [Algebra.IsAlgebraic ℚ F] [Fintype I] {a : I → F}
    (ha : ∀ i, a i ∈ geoUnity F) : absHeight a = 0 := by
  have h₁ : scalarHeight (1 : F) = 0 := by simpa using scalarHeight_pow (1 : F) 0
  apply le_antisymm _ (absHeight_nonneg _)
  refine (absHeight_le_sum _).trans_eq (Finset.sum_eq_zero fun i _ => ?_)
  obtain ⟨n,hn,he⟩ := ha i
  have h := scalarHeight_pow (a i) n
  rw [he,h₁] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

variable [Fintype I]

def geoPolarIndex (I : Type*) [Fintype I] : Fin (Fintype.card (I × I)) ≃ (I × I) :=
  (Fintype.equivFin _).symm

def geoPolarForms (I F : Type*) [Fintype I] [Field F] (d : ℕ)
    (t : Fin (Fintype.card (I × I))) : MvPolynomial I F :=
  X (geoPolarIndex I t).1 * X (geoPolarIndex I t).2 ^ d

def geoPolarWords (I : Type*) [Fintype I] (d : ℕ) (t : Fin (Fintype.card (I × I))) :
    Fin (d+1) → I := Fin.cons (geoPolarIndex I t).1 (fun _ => (geoPolarIndex I t).2)

omit [CharZero F] in
theorem geoPolarForms_homogeneous (d : ℕ) (t : Fin (Fintype.card (I × I))) :
    (geoPolarForms I F d t).IsHomogeneous (d+1) := by
  rw [geoPolarForms,Nat.add_comm]
  exact (isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _)

omit [CharZero F] in
theorem geoPolarForms_eval (d : ℕ) (c : Fin (Fintype.card (I × I)) → F) (x : I → F) :
    eval x (geoCombination (geoPolarForms I F d) c) =
      ∑ t, c t * veronese (d+1) x (geoPolarWords I d t) := by
  rw [← aeval_eq_eval,geo_form_combination_eval]
  simp [geoCombination,geoPolarForms,veronese,Fin.prod_univ_succ,geoPolarWords]

omit [CharZero F] in
theorem geoPolarForms_full (d : ℕ) (i k : I) :
    ∃ t, geoPolarForms I F d t = X i * X k ^ d := by
  exact ⟨(geoPolarIndex I).symm (i,k),by simp [geoPolarForms]⟩

end
end Bogomolov