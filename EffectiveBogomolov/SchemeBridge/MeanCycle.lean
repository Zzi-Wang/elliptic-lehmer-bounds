import SchemeBridge.Degree
import SchemeBridge.ChernCycle

/-! The cycle in the mixed intersection formula for the mean. All
dimensions are those of the schemes. The integral multiple of the
polarization is used on both sides, including the denominator D.
Identification with the analytic operator is a separate question. -/
open CategoryTheory AlgebraicGeometry Stacks.Chow
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] (L : Polarization A) (Z : Subvar A.left)

def codimOne (X : Scheme.{u}) := (dim X : ℤ) - 1

/-- Each of the two cross terms acts by three actual Chern operations
for pullback by addition, by the first projection, and by inclusion
after the second projection. -/
def incidence (M : Line A.left) (k : ℤ) :
    cyclesAt (domain A Z).hom (k+1) →+ cyclesAt (domain A Z).hom k :=
  crossCycle (domain A Z).hom (first A Z).left (second A Z).left
    (addition A Z).left M k

def lowerCycle : cyclesAt (domain A Z).hom (codimOne A.left+1+1) :=
  let k := codimOne A.left + 1 + 1
  let n := dim Z.val.subscheme - 1
  cutPower (domain A Z).hom (pullLine (second A Z).left L.line) k n
    (cycleAssociatedToClosedSubscheme (fieldChowSituation K) (domain A Z).hom
      (𝟙 (domain A Z).left) (k+n))

def pairedCycle (M : Line A.left) :
    cyclesAt (domain A Z).hom (codimOne A.left) :=
  incidence Z M (codimOne A.left)
    (incidence Z L.line (codimOne A.left + 1) (lowerCycle L Z))

def pushedCycle (M : Line A.left) : cyclesAt A.hom (codimOne A.left) :=
  pushToA A Z (codimOne A.left) (pairedCycle L Z M)

theorem pushedCycle_codimOne (M : Line A.left) (x : A.left)
    (hx : (pushedCycle L Z M).val x ≠ 0) :
    relativeDimension (fieldChowSituation K).dimensionFunction A.hom x =
      ((dim A.left : ℤ)-1 : ℤ) :=
  pushed_dimension A Z _ _ x hx

omit [IsAbelianVariety K A] [GrpObj A] in
theorem starting_dimension (hr : 0 < dim Z.val.subscheme) :
    codimOne A.left + 1 + 1 + ((dim Z.val.subscheme - 1 : ℕ):ℤ) =
      (dim A.left:ℤ) + dim Z.val.subscheme := by
  unfold codimOne
  omega


def integralDegree : ℤ :=
  let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  degreeWithRespectTo K A.hom Z.val.subschemeι (dim Z.val.subscheme)
    (dim_subscheme A Z) L.bundle L.ample

theorem degree_normalization :
    L.degree Z = (integralDegree L Z : ℝ) / (L.denominator : ℝ)^dim Z.val.subscheme := rfl

/-- The proper pushforward cycle with the rational coefficient of the
mean projection formula. -/
def mixedRationalCycle (M : Line A.left) :
    ℚ ⊗[ℤ] cyclesAt A.hom (codimOne A.left) :=
  (-(dim Z.val.subscheme:ℚ) / (2 * (integralDegree L Z : ℚ))) ⊗ₜ[ℤ] pushedCycle L Z M

def meanCycle := mixedRationalCycle L Z L.line

theorem clear_mean_denominator (hD : integralDegree L Z ≠ 0) :
    (2 * (integralDegree L Z:ℚ)) • meanCycle L Z =
      (-(dim Z.val.subscheme:ℚ)) ⊗ₜ[ℤ] pushedCycle L Z L.line := by
  rw [meanCycle,mixedRationalCycle,TensorProduct.smul_tmul', smul_eq_mul,
    mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hD))]

end SchemeBridge
end


