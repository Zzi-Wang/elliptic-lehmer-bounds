import Bogomolov.ArithFamilyPull

/-! Parallelogram comparison of heights in arbitrary dimension,
stable under homomorphisms and tensor products. -/
namespace Bogomolov
open Set Real
open scoped Pointwise
noncomputable section

variable {X Y I J F : Type*} [Field F] [AddCommGroup Y] [AddCommGroup X] [Fintype I]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : Y → I → F}
    {A B : SectionFamily Y F} {C D : ℝ}

def SectionFamily.Parallelogram (A : SectionFamily Y F) (C : ℝ) :=
  BoundedProjection (A.plus + A.minus).coords (2 • A.split).coords C

theorem SectionFamily.Parallelogram.nonneg (h : A.Parallelogram C) : 0 ≤ C :=
  BoundedProjection.nonneg h

theorem KummerPresentation.parallelogram_bound (H : KummerPresentation P) :
    ∃ C : ℝ, (sectionFamily P H.nonzero).Parallelogram C := by
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly H.forms H.quadratic
  let R := fun x : Y × Y => homogeneousEval a (segreSquare P x)
  let c := absHeight a + log (Fintype.card (Fin 2 → I × I))
  have he : equalProjective R (diagonalSeries (sumSeries P) (differenceSeries P)) := by
    intro x
    obtain ⟨t,ht,ht'⟩ := H.image x.1 x.2
    refine ⟨t,ht,?_⟩
    funext i
    exact (ha _ _).trans (congrFun ht' i)
  have h : ProjectiveExpansion R (seriesPower (segreSquare P) 2) a (fun _ t => t) :=
    fun _ _ => rfl
  have h₀ := boundedProjection_of_expansion he h (le_refl c)
  let Q := sectionFamily P H.nonzero
  have hQ : Q.sections = sectionSet P := rfl
  have h₁ : sectionSet Q.plus.coords = sectionSet (sumSeries P) := by
    rw [SectionFamily.plus,SectionFamily.pull_coords,sectionSet_comp,
      SectionFamily.sectionSet_coords,hQ,← sectionSet_comp]
    rfl
  have h₂ : sectionSet Q.minus.coords = sectionSet (differenceSeries P) := by
    rw [SectionFamily.minus,SectionFamily.pull_coords,sectionSet_comp,
      SectionFamily.sectionSet_coords,hQ,← sectionSet_comp]
    rfl
  have h₃ : sectionSet Q.split.coords = sectionSet (segreSquare P) := by
    rw [SectionFamily.split,SectionFamily.add_coords,sectionSet_diagonal,
      SectionFamily.pull_coords,SectionFamily.pull_coords,sectionSet_comp,sectionSet_comp,
      SectionFamily.sectionSet_coords,hQ,← sectionSet_comp,← sectionSet_comp,
      ← sectionSet_diagonal]
    rfl
  refine ⟨c,h₀.transfer ?_ ?_⟩
  · change sectionSet (Q.plus + Q.minus).coords = _
    rw [SectionFamily.add_coords,sectionSet_diagonal,sectionSet_diagonal,h₁,h₂]
  · change _ = sectionSet (2 • Q.split).coords
    rw [SectionFamily.smul_coords,sectionSet_power,sectionSet_power,h₃]

theorem SectionFamily.Parallelogram.add (h : A.Parallelogram C) (h' : B.Parallelogram D) :
    (A+B).Parallelogram (C+D) := by
  unfold Parallelogram at *
  rw [plus,minus,pull_add,pull_add,add_add_add_comm,split_add,smul_add]
  exact h.add h'

theorem SectionFamily.Parallelogram.smul (h : A.Parallelogram C) (n : ℕ) :
    (n • A).Parallelogram (n*C) := by
  unfold Parallelogram at *
  rw [plus,minus,pull_smul,pull_smul,← smul_add,split_smul,smul_comm]
  exact h.smul n

theorem SectionFamily.Parallelogram.pull (h : A.Parallelogram C) (u : X →+ Y) :
    (A.pull u).Parallelogram C := by
  let v := Prod.map u u
  have h₁ : A.plus.pull v = (A.pull u).plus := by
    rw [plus,plus,pull_comp,pull_comp]
    exact congrArg A.pull (funext fun x => (map_add u x.1 x.2).symm)
  have h₂ : A.minus.pull v = (A.pull u).minus := by
    rw [minus,minus,pull_comp,pull_comp]
    exact congrArg A.pull (funext fun x => (map_sub u x.1 x.2).symm)
  have h₃ : A.split.pull v = (A.pull u).split := by
    rw [split,split,pull_add,pull_comp,pull_comp,pull_comp,pull_comp]
    rfl
  have ht := BoundedProjection.pull h v
  rwa [pull_add,pull_smul,h₁,h₂,h₃] at ht

end
end Bogomolov
