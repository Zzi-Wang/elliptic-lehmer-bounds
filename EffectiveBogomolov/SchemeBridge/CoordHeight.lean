import SchemeBridge.Embedding
import SchemeBridge.Weil
import Mordell.AlgebraicGeometry.ProjectiveSpace.KPointCoordinates
open CategoryTheory AlgebraicGeometry Set Faltings
open scoped MonObj LinearAlgebra.Projectivization
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjBaseChange
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

theorem coord_point (x : Points A) :
    kPointProjectivization ((asSection A x).val ≫ φ.hom)
        (by rw [Category.assoc,φ.hom_over,(asSection A x).property]) =
      Projectivization.mk K (coord A φ x) (coord_nonzero A φ x) := by
  let y := (asSection A x).val ≫ φ.hom
  let a := IsLocalRing.closedPoint K
  let w := y ≫ (polynomialComparison K n).iso.hom
  have hy : y ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) = 𝟙 _ := by
    unfold y
    rw [Category.assoc,φ.hom_over,(asSection A x).property]
  have he : w = (asSection A x).val ≫ toProj A φ := Category.assoc _ _ _
  have hw : w ≫ projToSpecCoeff K n = 𝟙 _ := by
    rw [he,Category.assoc,toProj_over,(asSection A x).property]
  obtain ⟨i,hi⟩ := Faltings.exists_mem_basicOpen y a
  have hi' : ⊤ ≤ w ⁻¹ᵁ Proj.basicOpen (polyGrading K n) (MvPolynomial.X i) := by
    intro b _
    rwa [Subsingleton.elim b a]
  have hh : kPointProjectivization y hy = Projectivization.mk K
      (chartVal w i hi') (chartVal_ne_zero _ i hi') :=
    dictionary_eq_mk_chartVal y _ rfl hw i hi'
  refine hh.trans ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ?_)
  have hv : Bogomolov.Reads (w.base a) (chartVal w i hi') :=
    fun _ h => mem_asHomogeneousIdeal_iff_eval_chartVal w hw i hi' h a
  have hv' : Bogomolov.Reads (w.base a) (coord A φ x) := by
    rw [he]
    exact coord_read A φ x
  obtain ⟨c,_,hc⟩ := Bogomolov.Reads.smul_of_le hv hv' (chartVal_ne_zero _ i hi')
    (coord_nonzero A φ x) le_rfl
  exact ⟨c,hc.symm⟩

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [Smooth A.hom]

theorem coord_height (x : Points A) :
    φ.height (asSection A x) = Bogomolov.absHeight (coord A φ x) := by
  rw [ProjectiveEmbedding.height_eq_weilHeight_kPointProjectivization,coord_point, weilHeight_mk]

end SchemeBridge
end
