import Bogomolov.SignedRegular

/-! A concrete projective model for each final cut on the square.
The two endpoints of the index and their comparison system are
regular on this same model. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section
variable {A I J F : Type*} [Field F]

theorem SectionFamily.RegularOn.compose {R : A → I → F} {T : A → J → F}
    {Z : SectionFamily A F} (h : Z.RegularOn R) {e : ℕ} (he : RegularSeries T R e) :
    Z.RegularOn T := by
  obtain ⟨d,hd⟩ := h
  exact ⟨_,he.trans hd⟩

theorem SectionFamily.Recovers.compose {R : A → I → F} {T : A → J → F}
    {Z : SectionFamily A F} (h : Z.Recovers R) {e : ℕ} (he : RegularSeries R T e) :
    Z.Recovers T := by
  obtain ⟨d,hd⟩ := h
  exact ⟨_,hd.trans he⟩

variable [AddCommGroup A] (P : A → I → F) (N : SectionFamily A F) (σ : Bool) (b l : ℕ)

def signedBase := scaledDiagonal (N.signed σ).coords (segreSquare P) b l

variable {P N} (hp : ∀ x, P x ≠ 0)

include hp in
theorem signedBase_ne : ∀ x, signedBase P N σ b l x ≠ 0 :=
  scaledDiagonal_nonzero (N.signed σ).nonzero (fun z => outerVector_ne (hp z.1) (hp z.2)) b l

variable [Fintype I]

theorem signedBase_family (h : ∀ x, signedBase P N σ b l x ≠ 0) :
    sectionFamily (signedBase P N σ b l) h = signedFamily (sectionFamily P hp) N σ b l := by
  apply SectionFamily.ext
  rw [sectionFamily_sections,signedBase,scaledDiagonal,sectionSet_diagonal,sectionSet_power,
    sectionSet_power,SectionFamily.sectionSet_coords,signedFamily,SectionFamily.sections_add,
    SectionFamily.sections_smul,SectionFamily.sections_smul,family_split_eq]
  rfl

include hp in
theorem signedBase_closed (hN : N.RegularOn P) (hr : SignedRegular P)
    (hc : projectivelyClosed P) (hl : 0 < l) :
    projectivelyClosed (signedBase P N σ b l) := by
  obtain ⟨e,he⟩ := hN.signed hr σ
  exact (metricSeries_scaled he (closed_segre hc hc)
    (fun z => outerVector_ne (hp z.1) (hp z.2)) (N.signed σ).nonzero hl).1

omit [Fintype I] in
theorem signedBase_regular (hN : N.RegularOn P) (hr : SignedRegular P) :
    ∃ e, RegularSeries (segreSquare P) (signedBase P N σ b l) e := by
  obtain ⟨e,he⟩ := hN.signed hr σ
  exact ⟨_,(he.power b).diagonal ((RegularSeries.refl _).power l)⟩

omit [Fintype I] in
include hp in
theorem signedBase_inverse (hl : 0 < l) :
    ∃ e, RegularSeries (signedBase P N σ b l) (segreSquare P) e :=
  ⟨1,(metricSeries_inverse (P := segreSquare P) hl
    (fun z => outerVector_ne (hp z.1) (hp z.2))).pad
    (Q := seriesPower (N.signed σ).coords b)
    (fun z => veronese_ne b ((N.signed σ).nonzero z))⟩

end
end Bogomolov

