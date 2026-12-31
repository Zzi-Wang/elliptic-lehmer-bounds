import SchemeBridge.Cycles
import Bogomolov.ProjCharts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
open CategoryTheory AlgebraicGeometry Set MvPolynomial
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]
    {I : Type} [Fintype I] (j : A.left ⟶ Proj (homogeneousSubmodule I K))
    [IsClosedImmersion j]

theorem has_coordinates (x : Points A) :
    ∃ v : I → K, v ≠ 0 ∧ Bogomolov.Reads (j (atPoint A x)) v := by
  apply Bogomolov.exists_reads_closed
  have h : IsClosed ({atPoint A x} : Set A.left) := (closedEquiv A x).prop
  have hj := j.isClosedEmbedding.isClosedMap _ h
  rwa [image_singleton] at hj

/-- Homogeneous coordinates on an actual closed embedding, with no
choice of chart, chosen at each closed point. -/
def coords (x : Points A) : I → K := Classical.choose (has_coordinates A j x)

theorem coords_nonzero (x : Points A) : coords A j x ≠ 0 :=
  (Classical.choose_spec (has_coordinates A j x)).1

theorem reads_coords (x : Points A) :
    Bogomolov.Reads (j (atPoint A x)) (coords A j x) :=
  (Classical.choose_spec (has_coordinates A j x)).2

theorem coords_closed : Bogomolov.projectivelyClosed (coords A j) := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  exact Bogomolov.projectivelyClosed_of_embedding (atPoint A) (atPoint_range A)
    (j := j) j.isClosedEmbedding (reads_coords A j) (coords_nonzero A j)

theorem coords_topology : Bogomolov.zariski (coords A j) = pointTopology A := by
  let _ := pointTopology A
  have h : Topology.IsInducing (atPoint A) := .induced _
  exact (Bogomolov.proj_topology (e := fun x => j (atPoint A x))
    (reads_coords A j)).trans (j.isClosedEmbedding.isInducing.comp h).eq_induced.symm

theorem coords_separate (x y : Points A) (c : K) (hc : c ≠ 0)
    (he : coords A j x = c • coords A j y) : x = y :=
  atPoint_injective A (j.isClosedEmbedding.injective (Bogomolov.Reads.eq_of_smul
    (reads_coords A j x) (reads_coords A j y) (coords_nonzero A j x) hc he))

theorem coords_integral :
    @IsIrreducible _ (Bogomolov.zariski (coords A j)) univ := by
  rw [coords_topology]
  exact ambient_irreducible A

theorem coords_dimension (Z : Subvar A.left) :
    topologicalKrullDim Z.val.subscheme = Bogomolov.dimension (coords A j) (pointsOn A Z) :=
  coordinate_dimension A Z _ (coords_closed A j) (coords_nonzero A j) (coords_topology A j)

theorem coords_ambient :
    topologicalKrullDim A.left = Bogomolov.ambientDim (coords A j) :=
  ambient_coordinate_dimension A _ (coords_closed A j) (coords_nonzero A j) (coords_topology A j)

attribute [local instance] pointGroup

def modelOfForms (f : I × I → MvPolynomial (I × I) K)
    (hf : ∀ i, (f i).IsHomogeneous 2)
    (h : ∀ x y, ∃ c : K, c ≠ 0 ∧
      (fun i => (f i).eval (Bogomolov.segre (coords A j) x y)) =
        c • Bogomolov.segre (coords A j) (x+y) (x-y)) :
    Bogomolov.PolarizedModel (coords A j) :=
  ⟨⟨coords_nonzero A j,coords_closed A j,f,hf,h⟩,
    coords_separate A j,coords_integral A j⟩

end SchemeBridge
end
