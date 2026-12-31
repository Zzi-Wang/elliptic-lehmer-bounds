import SchemeBridge.NeronTate
import SchemeBridge.CoordinateDegree

/-! Paper V, Theorem 1 and its direct corollary on schemes. These are
the target propositions. Degrees are integral scheme intersection
numbers with the prescribed rational rescaling. -/
open CategoryTheory AlgebraicGeometry Bogomolov
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety K A]

theorem positive_codimension (X : Subvar A.left) (h : proper A X) :
    0 < dim A.left - dim X.val.subscheme := by
  let _ := abelian_projective A
  exact Nat.sub_pos_of_lt (dim_lt_of_proper A X h)

theorem dimension_at_least_two (X : Subvar A.left) (h : proper A X)
    (hd : 0 < dim X.val.subscheme) : 2 ≤ dim A.left := by
  have := positive_codimension A X h
  omega

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable {A} in
def Polarization.minimum (L : Polarization A) (X : Subvar A.left) :=
  schemeMinimum A X L.height

def PaperVBound (L : Polarization A) (X : Subvar A.left) : Prop :=
  baseConstant (dim A.left) / L.obstruction X ≤ L.minimum X

def PaperVDegreeBound (L : Polarization A) (X : Subvar A.left) : Prop :=
  baseConstant (dim A.left) *
    (L.volume / L.degree X) ^ ((↑(dim A.left - dim X.val.subscheme) : ℝ)⁻¹) ≤ L.minimum X

def PaperV : Prop :=
  ∀ (L : Polarization A) (X : Subvar A.left), proper A X →
    0 < dim X.val.subscheme → schemeTransverse A X → PaperVBound A L X

end SchemeBridge
end

