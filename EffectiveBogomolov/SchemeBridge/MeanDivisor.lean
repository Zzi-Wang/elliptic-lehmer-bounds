import SchemeBridge.CycleDivisor
import Mathlib.AlgebraicGeometry.Group.Smooth
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClass

/-! The mixed pushforward produces a rational Weil divisor on the abelian
variety itself. Its support and coefficients use the actual scheme generic
points. The local rings of the target are factorial. -/
open CategoryTheory AlgebraicGeometry Stacks.Chow
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

theorem abelian_smooth : Smooth A.hom := by
  have : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  exact smooth_of_grpObj A.hom

theorem abelian_regular (x : A.left) : IsRegularLocalRing (A.left.presheaf.stalk x) := by
  have := abelian_smooth A
  exact isRegularLocalRing_stalk_of_smooth_over_field A.hom x

theorem abelian_factorial (x : A.left) :
    UniqueFactorizationMonoid (A.left.presheaf.stalk x) := by
  have := abelian_regular A x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

theorem abelian_noetherian : IsLocallyNoetherian A.left :=
  LocallyOfFiniteType.isLocallyNoetherian A.hom

def codimOneWeil : cyclesAt A.hom (codimOne A.left) ≃+ WeilDivisor A.left :=
  let _ := abelian_integral A
  cycleDivisor A.hom (delta_dimension A.hom)

def rationalWeil :
    ℚ ⊗[ℤ] cyclesAt A.hom (codimOne A.left) ≃ₗ[ℚ] ℚ ⊗[ℤ] (WeilDivisor A.left) :=
  LinearEquiv.baseChange ℤ ℚ _ _ (codimOneWeil A).toIntLinearEquiv

variable {A} (L : Polarization A) (Z : Subvar A.left)

def mixedDivisor (M : Line A.left) : WeilDivisor A.left :=
  codimOneWeil A (pushedCycle L Z M)

theorem mixedDivisor_coeff (M : Line A.left) (B : PrimeDivisor A.left) :
    (mixedDivisor L Z M).val B = ∑ᶠ x ∈ (first A Z).left.base ⁻¹' {B.genericPoint},
      (pairedCycle L Z M).val x * ((first A Z).left.residueDegree x : ℤ) := by
  have := abelian_integral A
  exact pushed_coeff_of_dimension A Z _ _ B.genericPoint
    (relativeDimension_eq_sub_one_of_coheight_eq_one (fieldChowSituation K) A.hom
      (delta_dimension A.hom) B.coheight_genericPoint)

def meanDivisor : ℚ ⊗[ℤ] (WeilDivisor A.left) :=
  rationalWeil A (meanCycle L Z)

theorem meanDivisor_formula :
    meanDivisor L Z = (-(dim Z.val.subscheme:ℚ) / (2*(integralDegree L Z:ℚ))) ⊗ₜ[ℤ]
      (mixedDivisor L Z L.line) := rfl

theorem meanDivisor_cycle : (rationalWeil A).symm (meanDivisor L Z) = meanCycle L Z :=
  (rationalWeil A).symm_apply_apply _

end SchemeBridge
end
