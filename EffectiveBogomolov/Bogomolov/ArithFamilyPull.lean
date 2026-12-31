import Bogomolov.ArithProjectionCost

/-! Pullback and the two additions on a square, with their
compatibility with integral powers and sums of systems. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {X Y Z I J F : Type*} [Field F] {P : Y → I → F}
    {A B : SectionFamily Y F}

def SectionFamily.pull (A : SectionFamily Y F) (u : X → Y) :=
  sectionFamily (A.coords ∘ u) (fun _ => A.nonzero _)

theorem SectionFamily.pull_coords (A : SectionFamily Y F) (u : X → Y) :
    sectionSet (A.pull u).coords = sectionSet (A.coords ∘ u) :=
  (A.pull u).sectionSet_coords

omit [Field F] in
theorem sectionSet_comp (P : Y → I → F) (u : X → Y) :
    sectionSet (P ∘ u) = (fun f => f ∘ u) '' sectionSet P := by
  unfold sectionSet
  rw [← Set.range_comp]
  rfl

theorem SectionFamily.pull_sections (A : SectionFamily Y F) (u : X → Y) :
    (A.pull u).sections = (fun f => f ∘ u) '' A.sections := by
  rw [← A.sectionSet_coords,← sectionSet_comp]
  rfl

theorem sectionFamily_pull [Finite I] (hp : ∀ x, P x ≠ 0) (u : X → Y) :
    (sectionFamily P hp).pull u = sectionFamily (P ∘ u) (fun _ => hp _) := by
  apply SectionFamily.ext
  rw [SectionFamily.pull_sections,sectionFamily_sections]
  exact (sectionSet_comp P u).symm

theorem SectionFamily.pull_comp (A : SectionFamily Y F) (u : X → Y) (v : Z → X) :
    (A.pull u).pull v = A.pull (u ∘ v) := by
  apply SectionFamily.ext
  rw [pull_sections,pull_sections,pull_sections,Set.image_image]
  rfl

theorem SectionFamily.pull_add (A B : SectionFamily Y F) (u : X → Y) :
    (A+B).pull u = A.pull u + B.pull u := by
  apply SectionFamily.ext
  rw [pull_sections,sections_add,sections_add,pull_sections,pull_sections]
  ext z
  constructor
  · rintro ⟨_,⟨f,hf,g,hg,rfl⟩,rfl⟩
    exact ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
  · rintro ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨f*g,⟨_,hf,_,hg,rfl⟩,rfl⟩

theorem SectionFamily.pull_zero (u : X → Y) :
    (0 : SectionFamily Y F).pull u = 0 := by
  apply SectionFamily.ext
  rw [pull_sections,sections_zero,sections_zero]
  ext f
  simp only [Set.mem_image,Set.mem_one,exists_eq_left]
  exact eq_comm

theorem SectionFamily.pull_smul (A : SectionFamily Y F) (u : X → Y) (n : ℕ) :
    (n • A).pull u = n • A.pull u := by
  induction n with
  | zero => rw [zero_smul,zero_smul,pull_zero]
  | succ n ih => rw [succ_nsmul,succ_nsmul,pull_add,ih]

def SectionFamily.split (A : SectionFamily Y F) :=
  A.pull (Prod.fst : Y × Y → Y) + A.pull Prod.snd

theorem SectionFamily.split_add (A B : SectionFamily Y F) :
    (A+B).split = A.split+B.split := by
  rw [split,split,split,pull_add,pull_add,add_add_add_comm]

theorem SectionFamily.split_smul (A : SectionFamily Y F) (n : ℕ) :
    (n • A).split = n • A.split := by
  rw [split,split,pull_smul,pull_smul,smul_add]

theorem SectionFamily.split_sections (A : SectionFamily Y F) :
    sectionSet A.split.coords = sectionSet (segreSquare A.coords) := by
  rw [split,SectionFamily.add_coords,sectionSet_diagonal,pull_coords,pull_coords,
    ← sectionSet_diagonal]
  rfl

variable [AddCommGroup Y]

def SectionFamily.plus (A : SectionFamily Y F) :=
  A.pull (fun x : Y × Y => x.1+x.2)

def SectionFamily.minus (A : SectionFamily Y F) :=
  A.pull (fun x : Y × Y => x.1-x.2)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] {C : ℝ}

omit [AddCommGroup Y] in
theorem BoundedProjection.pull (h : BoundedProjection A.coords B.coords C) (u : X → Y) :
    BoundedProjection (A.pull u).coords (B.pull u).coords C := by
  have hv : BoundedProjection (A.coords ∘ u) (B.coords ∘ u) C := by
    obtain ⟨n,a,v,p,he,hp,hc⟩ := h
    exact ⟨n,a,v,p ∘ u,fun x => he _,fun x => hp _,hc⟩
  exact hv.transfer (A.pull_coords u) (B.pull_coords u).symm


omit [AddCommGroup Y] in
theorem SectionFamily.height_pull (A : SectionFamily Y F) (u : X → Y) (x : X) :
    (A.pull u).height x = A.height (u x) :=
  sectionSet_absHeight (A.pull_coords u) x

end
end Bogomolov
