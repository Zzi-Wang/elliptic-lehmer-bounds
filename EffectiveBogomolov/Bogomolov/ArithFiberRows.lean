import Bogomolov.ArithExtensionProduct
import Bogomolov.ArithSectionSets

/-! A row equality on arithmetic points remains an equality on the
entire geometric closure. -/
namespace Bogomolov
open Set MvPolynomial NumberField
noncomputable section

variable {X Y I J Z F : Type*} [Field F]
    {P : X → I → F} {Q : X → J → F} {R : Y → J → ℂ} {Z' : Y → Z → ℂ}
    {τ : F →+* ℂ} {f : X → Y}

def arithIndex (h : sectionSet P = sectionSet Q) : I → J :=
  (sectionSet_select h.le).choose

omit [Field F] in
theorem arithIndex_coord (h : sectionSet P = sectionSet Q) (x : X) (i : I) :
    P x i = Q x (arithIndex h i) := (sectionSet_select h.le).choose_spec x i

def arithRows (h : sectionSet P = sectionSet Q) (R : Y → J → ℂ) (y : Y) :=
  R y ∘ arithIndex h

theorem arithRows_scale (h : sectionSet P = sectionSet Q)
    (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ R (f x) = c • (τ ∘ Q x)) (x : X) :
    ∃ c : ℂ, c ≠ 0 ∧ arithRows h R (f x) = c • (τ ∘ P x) := by
  obtain ⟨c,hc,he⟩ := hf x
  refine ⟨c,hc,funext fun i => ?_⟩
  rw [arithRows,Function.comp_apply,he,Pi.smul_apply,Pi.smul_apply,
    Function.comp_apply,Function.comp_apply,arithIndex_coord h x i]

theorem arithRows_coord_eq (h : sectionSet P = sectionSet Q)
    (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ R (f x) = c • (τ ∘ Q x))
    (hc : @Continuous Y Y (zariski Z') (zariski R) id)
    (hd : arithFiber Z' f univ = univ)
    (j : J) (y : Y) :
    R y j = arithRows h R y (arithIndex h.symm j) := by
  let i := arithIndex h (arithIndex h.symm j)
  have he (x : X) : Q x j = Q x i :=
    (arithIndex_coord h.symm x j).trans (arithIndex_coord h x _)
  have hp : (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial J F).IsHomogeneous 1 :=
    (isHomogeneous_X _ j).sub (isHomogeneous_X _ i)
  have hz (x : X) (_ : x ∈ univ) :
      eval (Q x) (MvPolynomial.X j - MvPolynomial.X i) = 0 := by
    rw [map_sub,eval_X,eval_X,he,sub_self]
  have hy : y ∈ arithFiber Z' f univ := by rw [hd];exact mem_univ _
  have h₀ := arithFiber_vanish hc hf hp hz y hy
  change R y j = R y i
  simpa only [map_sub,map_X,eval_X,sub_eq_zero] using h₀

theorem arithRows_full (h : sectionSet P = sectionSet Q)
    (hf : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ R (f x) = c • (τ ∘ Q x))
    (hc : @Continuous Y Y (zariski Z') (zariski R) id)
    (hd : arithFiber Z' f univ = univ) :
    sectionSet (arithRows h R) = sectionSet R := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨arithIndex h i,rfl⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨arithIndex h.symm j,funext fun y => (arithRows_coord_eq h hf hc hd j y).symm⟩

theorem sectionSet_coordNorm [Fintype I] [Fintype J]
    (h : sectionSet P = sectionSet Q) (v : AbsoluteValue F ℝ) (x : X) :
    coordNorm v (P x) = coordNorm v (Q x) := by
  refine le_antisymm (coordNorm_le _ (coordNorm_nonneg _ _) fun i => ?_)
    (coordNorm_le _ (coordNorm_nonneg _ _) fun j => ?_)
  · rw [arithIndex_coord h]
    exact Finite.le_ciSup_of_le _ le_rfl
  · rw [arithIndex_coord h.symm]
    exact Finite.le_ciSup_of_le _ le_rfl

end
end Bogomolov
