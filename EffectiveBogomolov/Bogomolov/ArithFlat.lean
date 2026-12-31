import Bogomolov.ArithBaseDegree
import Bogomolov.ArithOrthogonal

/-! For fibre equations over a regular base parameter, the degree
condition for orthogonal correction follows from finite freeness of
horizontal sections of equal rank. -/
namespace Bogomolov
open Module Finset Ideal
noncomputable section
attribute [local instance] ArithmeticFibre.comm
variable {I Z A : Type*} [CommRing A] [Nontrivial A] [Fintype I] [Fintype Z]
    (C : ArithmeticFibre I Z) [∀ z, Algebra A (C.ring z)] {t : A}

def ArithmeticFibre.Above (t : A) : Prop :=
  ∀ z, ∃ u : C.ring z, IsUnit u ∧ algebraMap A (C.ring z) t = u * C.parameter z

omit [Nontrivial A] [Fintype Z] in
theorem ArithmeticFibre.component_dvd (ht : C.Above t) (z : Z) (i : I) :
    C.equation z i ∣ algebraMap A (C.ring z) t := by
  obtain ⟨u,_,hu⟩ := ht z
  rw [hu]
  exact dvd_mul_of_dvd_right
    ((dvd_pow_self _ (C.pos i).ne').trans
      (dvd_prod_of_mem (fun j => C.equation z j ^ C.mult j) (mem_univ i))) _

variable (a : (z : Z) → C.ring z)
    [∀ z, Free A (C.ring z ⧸ Ideal.span {a z})]
    [∀ z, Module.Finite A (C.ring z ⧸ Ideal.span {a z})]

omit [Fintype Z] in
theorem ArithmeticFibre.proper_flat (ht : C.Above t) (hr : IsLeftRegular t)
    (hf : 0 < Nat.card (A ⧸ Ideal.span {t})) : C.ProperCut a :=
  fun z i => cut_factor hr hf (C.component_dvd ht z i)

def ArithmeticFibre.rankSum (A : Type*) [CommRing A] [∀ z, Algebra A (C.ring z)] :=
  ∑ z, finrank A (C.ring z ⧸ Ideal.span {a z})

theorem ArithmeticFibre.baseDegree_flat (ht : C.Above t) :
    C.baseDegree a = (C.rankSum a A:ℝ) * Real.log (Nat.card (A ⧸ Ideal.span {t})) := by
  rw [rankSum,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨u,hu,he⟩ := ht z
  have h := cutLog_base (a z) t
  rw [he] at h
  refine Eq.trans ?_ h
  simpa only [one_mul] using
    (cutLog_unit_mul (a z) (C.parameter z) isUnit_one hu).symm

theorem ArithmeticFibre.mass_flat (ht : C.Above t) (hr : IsLeftRegular t)
    (hf : 0 < Nat.card (A ⧸ Ideal.span {t})) :
    C.mass (C.horizontal a) =
      (C.rankSum a A:ℝ) * Real.log (Nat.card (A ⧸ Ideal.span {t})) := by
  rw [C.horizontal_mass (C.proper_flat a ht hr hf),C.baseDegree_flat a ht]

theorem ArithmeticFibre.orthogonal_flat (hc : C.Connected) (ht : C.Above t)
    (hr : IsLeftRegular t) (hf : 0 < Nat.card (A ⧸ Ideal.span {t}))
    (b : (z : Z) → C.ring z)
    [∀ z, Free A (C.ring z ⧸ Ideal.span {b z})]
    [∀ z, Module.Finite A (C.ring z ⧸ Ideal.span {b z})]
    (hdeg : C.rankSum a A = C.rankSum b A) :
    let d := C.horizontal a - C.horizontal b
    ∃! y : I → ℝ, (∑ i, C.ratio y i) = 0 ∧ ∀ i, d i + C.degree y i = 0 := by
  apply C.orthogonal_lift hc (C.proper_flat a ht hr hf) (C.proper_flat b ht hr hf)
  rw [C.baseDegree_flat a ht,C.baseDegree_flat b ht,hdeg]

end
end Bogomolov
