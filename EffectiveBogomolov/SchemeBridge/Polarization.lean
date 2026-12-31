import SchemeBridge.Cycles
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import Bogomolov.LeadingTerm
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import Mordell.AbelianVariety.EvenOddClass
open CategoryTheory AlgebraicGeometry Set TopologicalSpace Order
open scoped MonObj Pointwise ENat
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [AlgebraicGeometry.IsAbelianVariety K A]

open scoped TensorProduct
open Stacks.Groupoids

/-- A symmetric ample rational line bundle, specified by an integral
symmetric ample multiple and its positive denominator. -/
structure Polarization where
  bundle : A.left.Modules
  invertible : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf bundle
  ample : letI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ invertible
          Scheme.Modules.IsAmple A.left bundle
  symmetric : Stacks.SheafOfModules.pullbackPicardClass (GrpObj.inv (X := A)).left
      bundle invertible = A.left.picardClass bundle invertible
  denominator : ℕ
  positive : 0 < denominator

variable {A} (L : Polarization A)

def Polarization.pic : Stacks.Picard.ofScheme A.left :=
  A.left.picardClass L.bundle L.invertible

def Polarization.rational : ℚ ⊗[ℤ] Stacks.Picard.ofScheme A.left :=
  ((L.denominator : ℚ)⁻¹) ⊗ₜ[ℤ] L.pic

omit [AlgebraicGeometry.IsAbelianVariety K A] in
theorem Polarization.pullback_pic {X : Scheme.{u}} (f : X ⟶ A.left) :
    Stacks.Picard.schemePullbackClassHom f L.pic =
      Stacks.SheafOfModules.pullbackPicardClass f L.bundle L.invertible :=
  Stacks.Picard.pullbackClass_classOf _ _ _

theorem Polarization.even : Faltings.IsEvenClass K A L.rational := by
  unfold Faltings.IsEvenClass Polarization.rational
  rw [LinearMap.baseChange_tmul]
  change _ ⊗ₜ[ℤ] Stacks.Picard.schemePullbackClassHom (GrpObj.inv (X := A)).left L.pic = _
  rw [L.pullback_pic,L.symmetric]
  rfl

theorem Polarization.squared (hcube : HasTheoremOfTheCube A) (n : ℤ) :
    Stacks.Picard.schemePullbackClassHom ((𝟙 A : A ⟶ A) ^ n).left L.pic =
      (n^2) • L.pic := by
  have h := zpowIdPicardClass_eq A L.bundle L.invertible hcube n
  have hn : triangularNumber n + triangularNumber (-n) = n ^ 2 := by
    nlinarith [two_mul_triangularNumber n, two_mul_triangularNumber (-n)]
  rw [L.pullback_pic]
  rw [L.symmetric] at h
  change _ = triangularNumber n • L.pic + triangularNumber (-n) • L.pic at h
  exact h.trans ((add_smul (triangularNumber n) (triangularNumber (-n)) L.pic).symm.trans
    (congrArg (fun z : ℤ => z • L.pic) hn))

def Polarization.degreeAt {X : Scheme.{u}} (i : X ⟶ A.left) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim X = d) : ℝ :=
  letI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  (degreeWithRespectTo K A.hom i d hd L.bundle L.ample : ℝ) / (L.denominator : ℝ)^d


theorem Polarization.squared_iso (hcube : HasTheoremOfTheCube A) (n : ℤ) :
    Nonempty (pullbackOver ((𝟙 A : A ⟶ A) ^ n) L.bundle ≅
      Stacks.SheafOfModules.schemeTensorPower A.left L.bundle L.invertible (n^2)) := by
  apply (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _
    (isInvertible_pullbackOver _ L.bundle L.invertible)
    (Stacks.SheafOfModules.isInvertible_schemeTensorPower A.left L.bundle L.invertible
      (n^2))).mp
  refine Eq.trans ?_ (Stacks.SheafOfModules.picardClass_schemeTensorPower A.left L.bundle
    L.invertible (n^2)).symm
  exact (L.pullback_pic _).symm.trans (L.squared hcube n)

end SchemeBridge
end
