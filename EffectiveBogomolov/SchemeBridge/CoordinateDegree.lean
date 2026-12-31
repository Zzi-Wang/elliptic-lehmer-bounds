import SchemeBridge.Embedding
import SchemeBridge.Degree
import Bogomolov.DiagonalForms
open CategoryTheory AlgebraicGeometry Set TopologicalSpace Order
open scoped MonObj ENat
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]

omit [IsAlgClosed K] [GrpObj A] [IsAbelianVariety K A] in
theorem has_embedding : ∃ n : ℕ, Nonempty (Faltings.ProjectiveEmbedding A.hom n) := by
  obtain ⟨n,i,hi,hif⟩ := (inferInstance : IsProjectiveVariety K A.hom).isProjective
  exact ⟨n,⟨⟨i,hi,hif⟩⟩⟩

theorem dim_lt_of_proper (Z : Subvar A.left) (hZ : proper A Z) :
    dim Z.val.subscheme < dim A.left := by
  obtain ⟨n,⟨φ⟩⟩ := has_embedding A
  rw [dim_of_equal (coord_subdim A φ Z),dim_of_equal (coord_dim A φ)]
  have hz := coord_points A φ Z hZ
  exact Bogomolov.dimension_strict _ (coord_nonzero A φ) hz.integral.1 hz.closed
    (coords_integral A (toProj A φ)) (ssubset_univ_iff.mpr hz.proper)


variable {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n) (L : Polarization A)
open Bogomolov

theorem obstruction_eq_coord (m : ℕ)
    (hA : L.volume = geomDegree (coord A φ) m univ)
    (hd : ∀ Z : Subvar A.left, L.degree Z = geomDegree (coord A φ) m (pointsOn A Z))
    (X : Subvar A.left) :
    L.obstruction X = delta (coord A φ) m (pointsOn A X) := by
  let e := obstructionEquiv A (coord_topology A φ) X
  unfold Polarization.obstruction delta iInf
  congr 1
  rw [← e.surjective.range_comp]
  congr 1
  funext Z
  change L.obstructionRatio Z.val = relativeDegree (coord A φ) m (pointsOn A Z.val)
  rw [Polarization.obstructionRatio,hA,hd,dim_of_equal (coord_dim A φ),
    dim_of_equal (coord_subdim A φ Z.val)]
  rfl

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem minimum_eq_coord (m : ℕ) (X : Subvar A.left) :
    schemeMinimum A X (canonical (coord A φ) m) =
      minimumHeight (coord A φ) m (pointsOn A X) :=
  scheme_minimum_eq A (coord_topology A φ) X _

theorem bound_iff_coord (m : ℕ)
    (hA : L.volume = geomDegree (coord A φ) m univ)
    (hd : ∀ Z : Subvar A.left, L.degree Z = geomDegree (coord A φ) m (pointsOn A Z))
    (X : Subvar A.left) :
    baseConstant (dim A.left) / L.obstruction X ≤ schemeMinimum A X (canonical (coord A φ) m) ↔
      ObstructionBound (coord A φ) m (pointsOn A X) := by
  rw [dim_of_equal (coord_dim A φ),obstruction_eq_coord A φ L m hA hd,minimum_eq_coord]
  rfl

end SchemeBridge
end
