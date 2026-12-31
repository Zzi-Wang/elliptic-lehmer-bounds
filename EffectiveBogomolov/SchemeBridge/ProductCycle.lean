import SchemeBridge.Polarization
import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardChow
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow
open scoped MonObj MonoidalCategory TensorProduct
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]
variable (Z : Subvar A.left)

abbrev inside : Over (Spec (.of K)) := Over.mk (Z.val.subschemeι ≫ A.hom)

abbrev includeSub : inside A Z ⟶ A := Over.homMk Z.val.subschemeι

abbrev domain := A ⊗ inside A Z

abbrev first : domain A Z ⟶ A := fst A (inside A Z)
abbrev second : domain A Z ⟶ A := snd A (inside A Z) ≫ includeSub A Z
abbrev addition : domain A Z ⟶ A := first A Z * second A Z

instance firstProper : IsProper (first A Z).left := by
  change IsProper (pullback.fst A.hom (Z.val.subschemeι ≫ A.hom))
  infer_instance

instance domainProper : IsProper (domain A Z).hom := by
  rw [← Over.w (first A Z)]
  infer_instance

abbrev cyclesAt {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (d : ℤ) :=
  CycleGroup (fieldChowSituation K) p d

/-- Proper pushforward along A × Z → A on cycle representatives. -/
def pushToA (d : ℤ) : cyclesAt (domain A Z).hom d →+ cyclesAt A.hom d :=
  properPushforwardHom (fieldChowSituation K) _ _ (first A Z).left (Over.w _) d

theorem pushed_dimension (d : ℤ) (c : cyclesAt (domain A Z).hom d)
    (x : A.left) (hc : (pushToA A Z d c).val x ≠ 0) :
    relativeDimension (fieldChowSituation K).dimensionFunction A.hom x = d :=
  (mem_cyclesOfDimension_iff_forall_point (fieldChowSituation K) A.hom d _).mp
    (pushToA A Z d c).prop x hc

theorem pushed_coeff (d : ℤ) (c : cyclesAt (domain A Z).hom d) (y : A.left) :
    (pushToA A Z d c).val y = ∑ᶠ x ∈ (first A Z).left.base ⁻¹' {y}, c.val x *
      (if relativeDimension (fieldChowSituation K).dimensionFunction (domain A Z).hom x =
          relativeDimension (fieldChowSituation K).dimensionFunction A.hom ((first A Z).left x)
        then ((first A Z).left.residueDegree x : ℤ) else 0) :=
  properPushforward_apply (fieldChowSituation K) _ _ (first A Z).left (Over.w _) d c y


theorem pushed_coeff_of_dimension (d : ℤ) (c : cyclesAt (domain A Z).hom d) (y : A.left)
    (hy : relativeDimension (fieldChowSituation K).dimensionFunction A.hom y = d) :
    (pushToA A Z d c).val y =
      ∑ᶠ x ∈ (first A Z).left.base ⁻¹' {y}, c.val x * ((first A Z).left.residueDegree x : ℤ) := by
  rw [pushed_coeff]
  apply finsum_congr
  intro x
  apply finsum_congr
  intro hx
  change (first A Z).left x = y at hx
  by_cases h : c.val x = 0
  · simp [h]
  have hdim := (mem_cyclesOfDimension_iff_forall_point (fieldChowSituation K)
    (domain A Z).hom d _).mp c.prop x h
  rw [hx,hdim,hy,ite_eq_left rfl]

end SchemeBridge
end
