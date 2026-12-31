import SchemeBridge.Coordinates
import Bogomolov.VeroneseBound
import Mordell.Height.Machine.EmbeddingHeight
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-! The projective embedding used for the height machine gives actual
closed, separating point coordinates on the abelian variety. -/
open CategoryTheory AlgebraicGeometry Set
open scoped MonObj LinearAlgebra.Projectivization
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjBaseChange
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

def toProj : A.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K) :=
  φ.hom ≫ (polynomialComparison K n).iso.hom

instance toProj_closed : IsClosedImmersion (toProj A φ) := by
  have := φ.isClosedImmersion
  unfold toProj
  infer_instance

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] in
theorem toProj_over : toProj A φ ≫ projToSpecCoeff K n = A.hom := by
  have h : (polynomialComparison K n).iso.hom ≫ projToSpecCoeff K n =
      projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K) :=
    (polynomialComparison K n).toBase
  rw [toProj,Category.assoc,h,φ.hom_over]

def coord (x : Points A) := coords A (toProj A φ) x

theorem coord_nonzero (x : Points A) : coord A φ x ≠ 0 :=
  coords_nonzero A _ x

theorem coord_closed : Bogomolov.projectivelyClosed (coord A φ) :=
  coords_closed A _

theorem coord_topology : Bogomolov.zariski (coord A φ) = pointTopology A :=
  coords_topology A _

theorem coord_separate (x y : Points A) (c : K) (hc : c ≠ 0)
    (he : coord A φ x = c • coord A φ y) : x = y :=
  coords_separate A (toProj A φ) x y c hc he

theorem coord_read (x : Points A) :
    Bogomolov.Reads (((asSection A x).val ≫ toProj A φ).base (IsLocalRing.closedPoint K))
      (coord A φ x) :=
  reads_coords A (toProj A φ) x

open Bogomolov in
def highModel {d : ℕ} (hd : 0 < d)
    (G : ((Fin d → Fin (n+1)) × (Fin d → Fin (n+1))) →
      MvPolynomial (Fin (n+1) ⊕ Fin (n+1)) K)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (biWeight _ _) (2*d,2*d))
    (he : ∀ x y, ∃ c : K, c ≠ 0 ∧
      (fun i => MvPolynomial.eval (Sum.elim (coord A φ x) (coord A φ y)) (G i)) =
        c • segre (veronese d ∘ coord A φ) (x+y) (x-y)) :
    PolarizedModel (veronese d ∘ coord A φ) :=
  modelOfBiforms hd (coord_nonzero A φ) (coord_closed A φ)
    (coord_separate A φ) (coords_integral A (toProj A φ)) G hG he


theorem coord_subdim (Z : Subvar A.left) :
    topologicalKrullDim Z.val.subscheme = Bogomolov.dimension (coord A φ) (pointsOn A Z) :=
  coords_dimension A (toProj A φ) Z

theorem coord_dim :
    topologicalKrullDim A.left = Bogomolov.ambientDim (coord A φ) :=
  coords_ambient A (toProj A φ)

theorem coord_points (Z : Subvar A.left) (hZ : proper A Z) :
    Bogomolov.IntegralProper (coord A φ) (pointsOn A Z) :=
  pointsOn_integral A (coord_topology A φ) Z hZ

theorem coord_transverse (Z : Subvar A.left) :
    schemeTransverse A Z ↔ Bogomolov.transverse (coord A φ) (pointsOn A Z) :=
  scheme_transverse_iff A (coord_topology A φ) Z

end SchemeBridge
end
