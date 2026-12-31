import SchemeBridge.DimIntrinsic
open CategoryTheory AlgebraicGeometry Set TopologicalSpace Order
open scoped MonObj ENat
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A]

variable (L : Polarization A)

def Polarization.volume : ℝ :=
  L.degreeAt (𝟙 A.left) (dim A.left) (dim_ambient A)

def Polarization.degree (Z : Subvar A.left) : ℝ :=
  L.degreeAt Z.val.subschemeι (dim Z.val.subscheme) (dim_subscheme A Z)

def Polarization.obstructionRatio (Z : Subvar A.left) : ℝ :=
  Bogomolov.ratio L.volume (L.degree Z) (dim A.left - dim Z.val.subscheme)

def Polarization.obstruction (X : Subvar A.left) : ℝ :=
  ⨅ Z : Obstructions A X, L.obstructionRatio Z.val

theorem Polarization.volume_eq {g : ℕ} (hg : topologicalKrullDim A.left = g) :
    L.volume = L.degreeAt (𝟙 A.left) g hg := by
  have h := dim_of_equal hg
  subst g
  rfl

theorem Polarization.degree_eq (Z : Subvar A.left) {d : ℕ}
    (hd : topologicalKrullDim Z.val.subscheme = d) :
    L.degree Z = L.degreeAt Z.val.subschemeι d hd := by
  have h := dim_of_equal hd
  subst d
  rfl

end SchemeBridge
end
