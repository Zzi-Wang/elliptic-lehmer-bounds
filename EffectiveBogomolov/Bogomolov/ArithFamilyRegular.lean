import Bogomolov.ArithSectionFamily
import Bogomolov.ArithOffDiagonal

/-! Regularity of finite systems and the dimension when the ambient
coordinates can be recovered. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {R : Y → J → F}
    {A B : SectionFamily Y F}

def SectionFamily.RegularOn (A : SectionFamily Y F) (R : Y → J → F) :=
  ∃ d, RegularSeries R A.coords d

def SectionFamily.Recovers (A : SectionFamily Y F) (R : Y → J → F) :=
  ∃ d, RegularSeries A.coords R d

theorem sectionFamily_regular [Finite I] (hp : ∀ x, P x ≠ 0) {d : ℕ} (h : RegularSeries R P d) :
    (sectionFamily P hp).RegularOn R :=
  ⟨d,sectionSet_regular_right (sectionFamily P hp).sectionSet_coords.le h⟩

theorem sectionFamily_self [Finite J] (hr : ∀ x, R x ≠ 0) :
    (sectionFamily R hr).RegularOn R :=
  sectionFamily_regular hr (RegularSeries.refl _)

theorem sectionFamily_recovers [Finite J] (hr : ∀ x, R x ≠ 0) :
    (sectionFamily R hr).Recovers R := by
  have he : sectionSet R = sectionSet (sectionFamily R hr).coords :=
    (sectionFamily R hr).sectionSet_coords.symm
  exact ⟨1,sectionSet_regular he.le⟩

theorem SectionFamily.RegularOn.add (ha : A.RegularOn R) (hb : B.RegularOn R) :
    (A+B).RegularOn R := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,sectionSet_regular_right (A.add_coords B).le (ha.diagonal hb)⟩

theorem SectionFamily.RegularOn.smul (ha : A.RegularOn R) (n : ℕ) :
    (n • A).RegularOn R := by
  obtain ⟨a,ha⟩ := ha
  exact ⟨a*n,sectionSet_regular_right (A.smul_coords n).le (ha.power n)⟩

theorem SectionFamily.Recovers.add (ha : A.Recovers R) (B : SectionFamily Y F) :
    (A+B).Recovers R := by
  obtain ⟨a,ha⟩ := ha
  rw [add_comm]
  exact ⟨a,sectionSet_regular_left (B.add_coords A).symm (ha.pad B.nonzero)⟩

theorem SectionFamily.Recovers.smul (ha : A.Recovers R) {n : ℕ} (hn : 0 < n) :
    (n • A).Recovers R := by
  cases n with
  | zero => omega
  | succ n =>
    rw [succ_nsmul,add_comm]
    exact ha.add _

theorem SectionFamily.Recovers.regular (ha : A.Recovers R) (hb : B.RegularOn R) :
    B.RegularOn A.coords := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a*b,ha.trans hb⟩

theorem SectionFamily.RegularOn.trans (ha : A.RegularOn R) (hb : B.RegularOn A.coords) :
    B.RegularOn R := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a*b,ha.trans hb⟩

variable [Fintype J] {S : Set Y}

theorem SectionFamily.RegularOn.integral (ha : A.RegularOn R)
    (hi : @IsIrreducible Y (zariski R) S) : @IsIrreducible Y (zariski A.coords) S := by
  obtain ⟨_,ha⟩ := ha
  exact ha.locus_integral hi

theorem SectionFamily.RegularOn.dimension_le (ha : A.RegularOn R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) :
    dimension A.coords S ≤ dimension R S := by
  obtain ⟨_,ha⟩ := ha
  rw [← slice_dimension A.coords S,← slice_dimension R S]
  exact (ha.pull _).dimension_le (fun _ => hr _) (fun _ => A.nonzero _) (arith_restrict_integral hi)

theorem SectionFamily.Recovers.dimension (h : A.Recovers R) (ha : A.RegularOn R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) :
    Bogomolov.dimension A.coords S = Bogomolov.dimension R S := by
  obtain ⟨_,h⟩ := h
  apply le_antisymm (ha.dimension_le hr hi)
  rw [← slice_dimension A.coords S,← slice_dimension R S]
  exact (h.pull _).dimension_le (fun _ => A.nonzero _) (fun _ => hr _)
    (arith_restrict_integral (ha.integral hi))

theorem SectionFamily.RegularOn.zariski_eq (ha : A.RegularOn R) (h : A.Recovers R) :
    zariski A.coords = zariski R := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,h⟩ := h
  exact TopologicalSpace.ext (funext fun U => propext
    ⟨continuous_def.mp ha.continuous U,continuous_def.mp h.continuous U⟩)

end
end Bogomolov
