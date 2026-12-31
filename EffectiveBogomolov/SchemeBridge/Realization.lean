import SchemeBridge.DegreeEquality
import SchemeBridge.HeightEquality

/-! A projective realization of a rational polarization, matching all
geometric degrees and the height on every point. -/
open CategoryTheory AlgebraicGeometry Bogomolov Set
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

/-- The point coordinates and their normalization on an actual abelian variety. -/
structure Realization (L : Polarization A) where
  I : Type
  [finite : Fintype I]
  P : Points A → I → K
  m : ℕ
  positive : 0 < m
  model : PolarizedModel P
  topology : zariski P = pointTopology A
  volume : L.volume = geomDegree P m univ
  degree : ∀ X : Subvar A.left, L.degree X = geomDegree P m (pointsOn A X)
  height : L.height = canonical P m

attribute [instance] Realization.finite

theorem Polarization.realizable (L : Polarization A) : Nonempty (Realization L) := by
  let _ := abelian_projective A
  obtain ⟨k,n,φ,d,hk,hφ,hd,⟨H⟩⟩ := L.exists_model
  let P := coord A φ
  have hp := coord_nonzero A φ
  refine ⟨{ I := Fin d → Fin (n+1)
            P := veronese d ∘ P
            m := d * (k*L.denominator)
            positive := mul_pos hd (mul_pos hk L.positive)
            model := H
            topology := (topology_veronese hd hp).trans (coord_topology A φ)
            volume := ?_
            degree := ?_
            height := ?_ }⟩
  · exact (coord_volume_eq φ L hk hφ).trans (veronese_degree hd hp _ univ_nonempty).symm
  · exact fun X => (coord_degree_eq φ L hk hφ X).trans
      (veronese_degree hd hp _ (pointsOn_irreducible A X).1).symm
  · exact (coord_height_eq φ L hk hφ).trans
      (veronese_canonical hd hp H.toKummerPresentation _).symm

def Polarization.realization (L : Polarization A) : Realization L :=
  Classical.choice L.realizable

end SchemeBridge
end

