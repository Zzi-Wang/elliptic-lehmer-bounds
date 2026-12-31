import SchemeBridge.SymmetricPicard
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorInvertibleSheaf

/-! Form the symmetric Picard class of the mixed incidence divisor.
Each prime divisor on A is Cartier because the local rings are regular.
The representative is a finite tensor product. -/
open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.Picard
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

theorem prime_cartier (B : PrimeDivisor A.left) :
    Stacks.Divisors.IsEffectiveCartierDivisor B.idealSheaf := by
  have := abelian_noetherian A
  have := B.integral
  exact isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid
    B.idealSheaf B.codimension_one (fun x _ => abelian_factorial A x)

def primeBundle (B : PrimeDivisor A.left) : ofScheme A.left :=
  let _ := prime_cartier A B
  A.left.picardClass (Stacks.Divisors.invertibleSheaf' B.idealSheaf)
    (Stacks.Divisors.isTensorInvertible_invertibleSheaf B.idealSheaf)

def divisorBundle : WeilDivisor A.left →+ ofScheme A.left :=
  weilSum A (primeBundle A)

theorem divisorBundle_eq (D : WeilDivisor A.left) :
    divisorBundle A D = ∑ B ∈ (weil_finite A D).toFinset, D.val B • primeBundle A B :=
  weilSum_finset A _ D

def cycleBundle : ℚ ⊗[ℤ] cyclesAt A.hom (codimOne A.left) →ₗ[ℚ] PicQ A :=
  (evenPart A).comp ((rationalWeilSum A (primeBundle A)).comp (rationalWeil A).toLinearMap)

variable {A} (L : Polarization A) (Z : Subvar A.left)

def mixedBundle (M : Line A.left) := divisorBundle A (mixedDivisor L Z M)

def meanBundle : PicQ A := cycleBundle A (meanCycle L Z)

theorem meanBundle_even : Faltings.IsEvenClass K A (meanBundle L Z) :=
  evenPart_even A (rationalWeilSum A (primeBundle A) (meanDivisor L Z))

theorem meanBundle_formula :
    meanBundle L Z = (-(dim Z.val.subscheme:ℚ) / (2*(integralDegree L Z:ℚ)) / 2) ⊗ₜ[ℤ]
      (mixedBundle L Z L.line + pullInv A (mixedBundle L Z L.line)) :=
  evenPart_tmul A _ _

theorem cycleBundle_even (c : ℚ ⊗[ℤ] cyclesAt A.hom (codimOne A.left)) :
    Faltings.IsEvenClass K A (cycleBundle A c) := evenPart_even A _

theorem cycleBundle_mixed (M : Line A.left) :
    cycleBundle A (mixedRationalCycle L Z M) =
      (-(dim Z.val.subscheme:ℚ) / (2*(integralDegree L Z:ℚ)) / 2) ⊗ₜ[ℤ]
        (mixedBundle L Z M + pullInv A (mixedBundle L Z M)) :=
  evenPart_tmul A _ _

end SchemeBridge
end
