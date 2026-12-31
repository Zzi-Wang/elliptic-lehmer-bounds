import Bogomolov.ArithFamilyDegree

/-! The first Hilbert degree on a surface pairs two systems
symmetrically when both recover the underlying coordinates. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F} {A B C : SectionFamily Y F} {S : Set Y}

theorem SectionFamily.trace_reindex (A : SectionFamily Y F)
    (h : sectionSet P = sectionSet Q) (S : Set Y) : A.trace P S = A.trace Q S := by
  have ht := Set.Subset.antisymm (sectionSet_slice h.le S) (sectionSet_slice h.ge S)
  have h₁ : sectionSet (diagonalSeries (arith_slice A.coords S) (arith_slice P S)) =
      sectionSet (diagonalSeries (arith_slice A.coords S) (arith_slice Q S)) := by
    rw [sectionSet_diagonal,sectionSet_diagonal,ht]
  have h₂ : biRank (arith_slice A.coords S) (arith_slice P S) =
      biRank (arith_slice A.coords S) (arith_slice Q S) := by
    funext k
    rw [biRank,biRank,sectionSet_linear ht]
  rw [trace,trace,firstDegree,firstDegree,projectiveMixed,projectiveMixed,h₂,sectionSet_dimension h₁]

theorem SectionFamily.trace_base (A : SectionFamily Y F) (hp : ∀ x, P x ≠ 0) (S : Set Y) :
    A.trace (sectionFamily P hp).coords S = A.trace P S :=
  A.trace_reindex (sectionFamily P hp).sectionSet_coords S

theorem arith_surface_polynomial {e d : ℕ} (h : RegularSeries P Q e)
    (g : RegularSeries Q P d) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) S)
    (hd : dimension (diagonalSeries P Q) S = 2) :
    projectiveDegree (diagonalSeries P Q) S =
      projectiveDegree P S + 2*firstDegree P Q S + projectiveDegree Q S := by
  have : Nonempty S := hi.1.to_subtype
  let p := arith_slice P S
  let q := arith_slice Q S
  have hr : RegularSeries p q e := h.pull _
  have hs : RegularSeries q p d := g.pull _
  obtain ⟨_,hr'⟩ := hr.rational
  obtain ⟨_,hs'⟩ := hs.rational
  have hi' := arith_restrict_integral hi
  rw [show (fun y : S => diagonalSeries P Q y) = diagonalSeries p q from rfl] at hi'
  have hd' := (slice_dimension _ _).trans hd
  rw [show arith_slice (diagonalSeries P Q) S = diagonalSeries p q from rfl] at hd'
  rw [← slice_degree P S,← slice_degree Q S,← slice_degree (diagonalSeries P Q) S]
  exact surface_degree_add (fun _ => hp _) (fun _ => hq _) hi' hd' hr' hs'

theorem SectionFamily.degree_surface_add (ha : A.RegularOn P) (hb : B.RegularOn P)
    (hA : A.Recovers P) (hB : B.Recovers P)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski P) S) (hd : dimension P S = 2) :
    (A+B).degree S = A.degree S + 2*A.trace B.coords S + B.degree S := by
  have h₁ := (ha.add hb).integral hi
  have h₂ := ((hA.add B).dimension (ha.add hb) hp hi).trans hd
  rw [sectionSet_topology (A.add_coords B)] at h₁
  rw [sectionSet_dimension (A.add_coords B)] at h₂
  obtain ⟨_,h₃⟩ := hA.regular hb
  obtain ⟨_,h₄⟩ := hB.regular ha
  rw [degree,sectionSet_degree (A.add_coords B)]
  exact arith_surface_polynomial h₃ h₄ A.nonzero B.nonzero h₁ h₂

theorem SectionFamily.trace_comm (ha : A.RegularOn P) (hb : B.RegularOn P)
    (hA : A.Recovers P) (hB : B.Recovers P)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski P) S) (hd : dimension P S = 2) :
    A.trace B.coords S = B.trace A.coords S := by
  have h₁ := degree_surface_add ha hb hA hB hp hi hd
  have h₂ := degree_surface_add hb ha hB hA hp hi hd
  rw [add_comm B A] at h₂
  linarith

theorem SectionFamily.surface_cut_degree [IsAlgClosed F]
    (ha : A.RegularOn P) (hA : A.Recovers P) (hp : ∀ x, P x ≠ 0)
    (hc : projectivelyClosed P) {T : Set Y} {m : ℕ}
    (hl : ProjectiveFlag P S T 1 m) (hd : dimension P S = 2)
    (hb : sectionFamily P hp = B) :
    2*A.degree T = m*((A+B).degree S - A.degree S - B.degree S) := by
  subst B
  have he := degree_surface_add ha (sectionFamily_self hp) hA (sectionFamily_recovers hp)
    hp hl.start_integral hd
  rw [trace_base] at he
  rw [he,degree_on_flag hl ha hA hp hc hd]
  ring

end
end Bogomolov
