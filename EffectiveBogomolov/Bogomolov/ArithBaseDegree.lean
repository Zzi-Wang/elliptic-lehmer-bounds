import Bogomolov.ArithQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Ideal.Int

/-! Reduction of a finite flat horizontal chart. The degree at a
principal fibre is its rank times the logarithm of the residue order. -/
namespace Bogomolov
open Ideal Module
noncomputable section

variable {A : Type*} [CommRing A] [Nontrivial A]
    (B : Type*) [CommRing B] [Algebra A B] [Free A B] [Module.Finite A B]

theorem free_reduction_card (t : A) :
    Nat.card (B ⧸ Ideal.span {algebraMap A B t}) =
      Nat.card (A ⧸ Ideal.span {t}) ^ finrank A B := by
  let e := (finBasis A B).equivFun
  let J := Ideal.span {t}
  let I := Ideal.span {algebraMap A B t}
  let φ : B →+ (Fin (finrank A B) → A ⧸ J) :=
    ⟨⟨fun x i => Ideal.Quotient.mk J (e x i),by ext; simp⟩,by intro x y; ext; simp⟩
  have hφ : Function.Surjective φ := by
    intro y
    choose x hx using fun i => (show ∃ a, Ideal.Quotient.mk J a = y i from
      Ideal.Quotient.mk_surjective _)
    refine ⟨e.symm x,?_⟩
    funext i
    change Ideal.Quotient.mk J (e (e.symm x) i) = _
    rw [e.apply_symm_apply,hx]
  have he (x : B) : φ x = 0 ↔ ∀ i, t ∣ e x i := by
    rw [funext_iff]
    exact forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hI : φ.ker = I.toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker,he]
    change (∀ i, t ∣ e x i) ↔ x ∈ Ideal.span {algebraMap A B t}
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hx
      choose y hy using hx
      refine ⟨e.symm y,e.injective ?_⟩
      rw [← Algebra.smul_def,map_smul,e.apply_symm_apply]
      exact funext hy
    · rintro ⟨y,rfl⟩ i
      rw [← Algebra.smul_def,map_smul]
      exact ⟨_,rfl⟩
  have hc := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [hI,Nat.card_fun,Nat.card_fin] at hc
  exact hc

theorem free_regular {t : A} (ht : IsLeftRegular t) :
    IsLeftRegular (algebraMap A B t) := by
  let e := (finBasis A B).equivFun
  intro x y h
  change algebraMap A B t * x = algebraMap A B t * y at h
  rw [← Algebra.smul_def,← Algebra.smul_def] at h
  have he := congrArg e h
  rw [map_smul,map_smul] at he
  exact e.injective (funext fun i => ht (congrFun he i))

variable {R : Type*} [CommRing R] [Algebra A R]

theorem cutCard_base (a : R) [Free A (R ⧸ Ideal.span {a})]
    [Module.Finite A (R ⧸ Ideal.span {a})] (t : A) :
    cutCard a (algebraMap A R t) =
      Nat.card (A ⧸ Ideal.span {t}) ^ finrank A (R ⧸ Ideal.span {a}) := by
  rw [cutCard_quot]
  exact free_reduction_card (R ⧸ Ideal.span {a}) t

theorem cutLog_base (a : R) [Free A (R ⧸ Ideal.span {a})]
    [Module.Finite A (R ⧸ Ideal.span {a})] (t : A) :
    cutLog a (algebraMap A R t) =
      (finrank A (R ⧸ Ideal.span {a}):ℝ) * Real.log (Nat.card (A ⧸ Ideal.span {t})) := by
  rw [cutLog,cutCard_base,Nat.cast_pow,Real.log_pow]

theorem cutLog_int (a : R) [Free ℤ (R ⧸ Ideal.span {a})]
    [Module.Finite ℤ (R ⧸ Ideal.span {a})] (p : ℕ) :
    cutLog a (p:R) = (finrank ℤ (R ⧸ Ideal.span {a}):ℝ) * Real.log p := by
  simpa only [map_natCast,Int.card_ideal_quot] using cutLog_base a (p:ℤ)


theorem cut_factor {a : R} [Free A (R ⧸ Ideal.span {a})]
    [Module.Finite A (R ⧸ Ideal.span {a})] {t : A}
    (ht : IsLeftRegular t) (hA : 0 < Nat.card (A ⧸ Ideal.span {t}))
    {g : R} (hd : g ∣ algebraMap A R t) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a}) g) ∧ 0 < cutCard a g := by
  have hreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a}) (algebraMap A R t)) :=
    free_regular (A := A) (R ⧸ Ideal.span {a}) ht
  have hp : 0 < cutCard a (algebraMap A R t) := by
    rw [cutCard_base]
    exact pow_pos hA _
  obtain ⟨k,hk⟩ := hd
  rw [hk,map_mul,mul_comm] at hreg
  have hg := hreg.of_mul
  rw [hk,cutCard_mul hg] at hp
  exact ⟨hg,Nat.pos_of_mul_pos_right hp⟩

end
end Bogomolov
