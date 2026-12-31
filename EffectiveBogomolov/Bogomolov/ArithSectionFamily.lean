import Bogomolov.ArithSectionSets

/-! The commutative monoid of finite basepoint-free families of
functions. Addition takes all pairwise products. Coordinates are
indexed by the finite set itself, so reordering and repetitions
disappear from computations. -/
namespace Bogomolov
open Set Module
open scoped Pointwise
noncomputable section

def sectionFamilies (Y F : Type*) [Field F] : Submonoid (Set (Y → F)) where
  carrier := {A | A.Finite ∧ ∀ x, ∃ f ∈ A, f x ≠ 0}
  one_mem' := ⟨Set.finite_one,fun _ => ⟨1,Set.mem_one.mpr rfl,one_ne_zero⟩⟩
  mul_mem' := by
    intro A B hA hB
    refine ⟨hA.1.mul hB.1,fun x => ?_⟩
    obtain ⟨a,ha,ha'⟩ := hA.2 x
    obtain ⟨b,hb,hb'⟩ := hB.2 x
    exact ⟨a*b,⟨a,ha,b,hb,rfl⟩,mul_ne_zero ha' hb'⟩

abbrev SectionFamily (Y F : Type*) [Field F] := Additive ↥(sectionFamilies Y F)

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

def SectionFamily.sections (A : SectionFamily Y F) := A.toMul.val

theorem SectionFamily.ext {A B : SectionFamily Y F} (h : A.sections = B.sections) : A = B :=
  congrArg Additive.ofMul (show A.toMul = B.toMul from Subtype.ext h)

theorem SectionFamily.sections_add (A B : SectionFamily Y F) :
    (A+B).sections = A.sections * B.sections := rfl

theorem SectionFamily.sections_zero : (0 : SectionFamily Y F).sections = 1 := rfl

theorem SectionFamily.sections_smul (n : ℕ) (A : SectionFamily Y F) :
    (n • A).sections = A.sections^n := by
  induction n with
  | zero => rw [zero_smul,pow_zero,sections_zero]
  | succ n ih => rw [succ_nsmul,sections_add,ih,pow_succ]

def SectionFamily.Index (A : SectionFamily Y F) := ↥A.sections

instance SectionFamily.finiteIndex (A : SectionFamily Y F) : Fintype A.Index :=
  A.toMul.prop.1.fintype

def SectionFamily.coords (A : SectionFamily Y F) (x : Y) (i : A.Index) := i.val x

theorem SectionFamily.nonzero (A : SectionFamily Y F) (x : Y) : A.coords x ≠ 0 := by
  obtain ⟨f,hf,hf'⟩ := A.toMul.prop.2 x
  exact Function.ne_iff.mpr ⟨⟨f,hf⟩,hf'⟩

theorem SectionFamily.sectionSet_coords (A : SectionFamily Y F) :
    sectionSet A.coords = A.sections := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact i.prop
  · exact fun hf => ⟨⟨f,hf⟩,rfl⟩

def sectionFamily [Finite I] (P : Y → I → F) (hp : ∀ x, P x ≠ 0) : SectionFamily Y F :=
  Additive.ofMul ⟨sectionSet P, Set.finite_range _, fun x => by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
    exact ⟨_,mem_range_self i,hi⟩⟩

theorem sectionFamily_sections [Finite I] (hp : ∀ x, P x ≠ 0) :
    (sectionFamily P hp).sections = sectionSet P := rfl

theorem sectionFamily_coords (A : SectionFamily Y F) :
    sectionFamily A.coords A.nonzero = A := SectionFamily.ext A.sectionSet_coords

theorem SectionFamily.add_coords (A B : SectionFamily Y F) :
    sectionSet (A+B).coords = sectionSet (diagonalSeries A.coords B.coords) := by
  rw [sectionSet_coords,sections_add,sectionSet_diagonal,sectionSet_coords,sectionSet_coords]

theorem SectionFamily.smul_coords (A : SectionFamily Y F) (n : ℕ) :
    sectionSet (n • A).coords = sectionSet (seriesPower A.coords n) := by
  rw [sectionSet_coords,sections_smul,sectionSet_power,sectionSet_coords]

theorem SectionFamily.scaled_coords (A B : SectionFamily Y F) (a b : ℕ) :
    sectionSet (a • A+b • B).coords = sectionSet (scaledDiagonal A.coords B.coords a b) := by
  rw [sectionSet_coords,sections_add,sections_smul,sections_smul,sectionSet_scaled,
    sectionSet_coords,sectionSet_coords]

theorem sectionFamily_diagonal [Finite I] [Finite J] (hp : ∀ x, P x ≠ 0)
    (hq : ∀ x, Q x ≠ 0) :
    sectionFamily (diagonalSeries P Q) (diagonal_nonzero hp hq) =
      sectionFamily P hp + sectionFamily Q hq := SectionFamily.ext (sectionSet_diagonal P Q)

theorem sectionFamily_power [Finite I] (hp : ∀ x, P x ≠ 0) (n : ℕ) :
    sectionFamily (seriesPower P n) (fun x => veronese_ne n (hp x)) =
      n • sectionFamily P hp := by
  apply SectionFamily.ext
  rw [SectionFamily.sections_smul]
  exact sectionSet_power P n

end
end Bogomolov
