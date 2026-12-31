import Bogomolov.ArithFamilyRegular

/-! The geometric degree, and the additive mixed degree with one
varying family on a fixed integral locus. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {R : Y → J → F}
    {A B : SectionFamily Y F} {S : Set Y}

def SectionFamily.degree (A : SectionFamily Y F) (S : Set Y) :=
  projectiveDegree A.coords S

def SectionFamily.trace [Fintype J] (A : SectionFamily Y F) (R : Y → J → F) (S : Set Y) :=
  firstDegree A.coords R S

theorem SectionFamily.degree_pos (A : SectionFamily Y F) (h : S.Nonempty) :
    0 < A.degree S := projectiveDegree_pos _ A.nonzero h

theorem sectionFamily_degree [Fintype I] (hp : ∀ x, P x ≠ 0) (S : Set Y) :
    (sectionFamily P hp).degree S = projectiveDegree P S :=
  sectionSet_degree (sectionFamily P hp).sectionSet_coords S

variable [Fintype J]

theorem SectionFamily.trace_nonneg (A : SectionFamily Y F) (R : Y → J → F) (S : Set Y) :
    0 ≤ A.trace R S := projectiveMixed_nonneg _ _ _

theorem sectionFamily_trace [Fintype I] (hp : ∀ x, P x ≠ 0) (R : Y → J → F) (S : Set Y) :
    (sectionFamily P hp).trace R S = firstDegree P R S :=
  sectionSet_firstDegree (sectionFamily P hp).sectionSet_coords R S

theorem SectionFamily.trace_self (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) S) (hd : 0 < dimension R S) :
    (sectionFamily R hr).trace R S = projectiveDegree R S := by
  rw [sectionFamily_trace,firstDegree]
  let r := dimension R S - 1
  have h₀ : dimension (arith_slice R S) univ = r+1 := by rw [slice_dimension];unfold r;omega
  have h₁ := (RegularSeries.refl (arith_slice R S)).mixed_saturated
    (fun _ => hr _) (fun _ => hr _) (arith_restrict_integral hi) h₀
    (d := 1) ⟨0,by simp⟩
  rwa [Nat.cast_one,one_mul,slice_degree] at h₁

theorem SectionFamily.trace_add (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : 0 < dimension R S) :
    (A+B).trace R S = A.trace R S + B.trace R S := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  rw [trace,sectionSet_firstDegree (A.add_coords B)]
  have h₁ : RegularSeries (arith_slice R S) (arith_slice A.coords S) _ := ha.pull _
  have h₂ : RegularSeries (arith_slice R S) (arith_slice B.coords S) _ := hb.pull _
  exact projectiveMixed_add h₁ h₂ (fun _ => A.nonzero _) (fun _ => B.nonzero _)
    (fun _ => hr _) (arith_restrict_integral hi) (slice_dimension R S) hd

theorem SectionFamily.trace_smul (ha : A.RegularOn R) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) S) (hd : 0 < dimension R S) (n : ℕ) :
    (n • A).trace R S = n * A.trace R S := by
  induction n with
  | zero =>
    have h₀ := trace_add (ha.smul 0) ha hr hi hd
    rw [zero_smul,zero_add] at h₀
    rw [zero_smul,Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [succ_nsmul,trace_add (ha.smul n) ha hr hi hd,ih,Nat.cast_succ,add_mul,one_mul]

theorem SectionFamily.trace_curve (ha : A.RegularOn R) (h : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) : A.trace R S = A.degree S := by
  have : Nonempty S := hi.1.to_subtype
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,h⟩ := h
  have h₁ : RegularSeries (arith_slice R S) (arith_slice A.coords S) _ := ha.pull _
  have h₂ : RegularSeries (arith_slice A.coords S) (arith_slice R S) _ := h.pull _
  have h₃ := arith_restrict_integral hi
  have h₄ := (h₁.diagonal (RegularSeries.refl _)).irreducible h₃
  have h₅ (x : S) : arith_slice A.coords S x ≠ 0 := A.nonzero _
  have h₆ (x : S) : arith_slice R S x ≠ 0 := hr _
  obtain ⟨_,hc⟩ := h₂.rational
  have he := projectiveMixed_left h₅ h₆ h₄ hc
  have hd' := (h₁.diagonal_dimension h₆ h₅ h₃).trans ((slice_dimension R S).trans hd)
  rw [hd',slice_degree] at he
  exact he

theorem SectionFamily.degree_on_flag [IsAlgClosed F] {k m : ℕ} {T : Set Y}
    (hl : ProjectiveFlag R S T k m) (ha : A.RegularOn R) (h : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hc : projectivelyClosed R) (hd : dimension R S = 1+k) :
    A.degree T = m * A.trace R S := by
  rw [← trace_curve ha h hr hl.integral (hl.degree hr hd).1]
  obtain ⟨_,ha⟩ := ha
  exact hl.first_degree ha A.nonzero hr hc (r := 0) hd

end
end Bogomolov
