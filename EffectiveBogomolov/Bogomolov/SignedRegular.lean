import Bogomolov.SignedFamily

/-! Regularity of the split, sum and difference families on the
actual graph model. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section
variable {A I J F : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} {M N : SectionFamily A F}

def lawSeries (P : A → I → F) (σ : Bool) :=
  if σ then sumSeries P else differenceSeries P

def SignedRegular (P : A → I → F) :=
  ∀ σ, ∃ d, RegularSeries (segreSquare P) (lawSeries P σ) d

theorem PolarizedModel.signedRegular (H : PolarizedModel P) : SignedRegular P := by
  rintro (_ | _)
  · exact ⟨2,H.regular_difference⟩
  · exact ⟨2,H.regular_sum⟩

theorem PolarizedModel.orbitPair_signedRegular [IsAlgClosed F] (H : PolarizedModel P) (k : ℕ) :
    SignedRegular (orbitPair P k) := by
  have h := (H.orbitPair_inverse k).square (orbitPair_nonzero H.nonzero k)
  have h' := H.orbitPair_regular k
  rintro (_ | _)
  · exact ⟨_,h.trans (H.difference_pull h')⟩
  · exact ⟨_,h.trans (H.sum_pull h')⟩

omit [Fintype I] [AddCommGroup A] in
theorem family_split_eq [Finite I] (hp : ∀ x, P x ≠ 0) :
    (sectionFamily P hp).split = sectionFamily (segreSquare P)
      (fun z => outerVector_ne (hp z.1) (hp z.2)) := by
  rw [SectionFamily.split,sectionFamily_pull,sectionFamily_pull,← sectionFamily_diagonal]
  rfl

omit [Fintype I] [AddCommGroup A] in
theorem SectionFamily.RegularOn.split (hm : M.RegularOn P) (hp : ∀ x, P x ≠ 0) :
    M.split.RegularOn (segreSquare P) := by
  obtain ⟨d,h⟩ := hm
  exact ⟨d+d,sectionSet_regular_right M.split_sections.le (h.square hp)⟩

omit [Fintype I] in
theorem SectionFamily.RegularOn.signed (hm : M.RegularOn P) (hr : SignedRegular P) (σ : Bool) :
    (M.signed σ).RegularOn (segreSquare P) := by
  obtain ⟨d,h⟩ := hm
  obtain ⟨e,he⟩ := hr σ
  cases σ
  · exact ⟨e*d,sectionSet_regular_right ((M.pull_coords _).le)
      (he.trans (h.pull (fun z : A × A => z.1-z.2)))⟩
  · exact ⟨e*d,sectionSet_regular_right ((M.pull_coords _).le)
      (he.trans (h.pull (fun z : A × A => z.1+z.2)))⟩

variable (hp : ∀ x, P x ≠ 0) (σ : Bool) (a p : ℕ)

theorem signedFamily_regular (hm : M.RegularOn P) (hr : SignedRegular P) :
    (signedFamily (sectionFamily P hp) M σ a p).RegularOn (segreSquare P) :=
  ((hm.signed hr σ).smul a).add (((sectionFamily_self hp).split hp).smul p)

omit [AddCommGroup A] in
theorem splitFamily_regular (hm : M.RegularOn P) :
    (splitFamily (sectionFamily P hp) M a p).RegularOn (segreSquare P) :=
  ((hm.split hp).smul a).add (((sectionFamily_self hp).split hp).smul p)

theorem signedFamily_recovers (h : 0 < p) :
    (signedFamily (sectionFamily P hp) M σ a p).Recovers (segreSquare P) := by
  rw [signedFamily,add_comm,family_split_eq]
  exact ((sectionFamily_recovers _).smul h).add _

omit [AddCommGroup A] in
theorem splitFamily_recovers (h : 0 < p) :
    (splitFamily (sectionFamily P hp) M a p).Recovers (segreSquare P) := by
  rw [splitFamily,add_comm,family_split_eq]
  exact ((sectionFamily_recovers _).smul h).add _

omit [Fintype I] in
theorem reverseFamily_regular (hm : M.RegularOn P) (hn : N.RegularOn P) (hr : SignedRegular P) :
    (reverseFamily M N σ a p).RegularOn (segreSquare P) :=
  ((hm.signed hr (!σ)).smul _).add ((hn.signed hr (!σ)).smul _)

omit [Fintype I] [AddCommGroup A] in
theorem SectionFamily.Recovers.split (hm : M.Recovers P) :
    M.split.Recovers (segreSquare P) := by
  obtain ⟨d,h⟩ := hm
  exact ⟨_,sectionSet_regular_left M.split_sections.symm (h.square M.nonzero)⟩

end
end Bogomolov

