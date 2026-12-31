import SchemeBridge.Subvariety
import Bogomolov.Krull
open CategoryTheory AlgebraicGeometry Set TopologicalSpace Order
open scoped MonObj Pointwise ENat
noncomputable section
universe u
namespace SchemeBridge

theorem krull_closed_points {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [JacobsonSpace Y] {e : X → Y} (he : Topology.IsInducing e)
    (hr : Set.range e = closedPoints Y) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have recover (Z : IrreducibleCloseds Y) : closure (e '' (e ⁻¹' (Z : Set Y))) = Z := by
    rw [image_preimage_eq_inter_range, hr,closure_inter_closedPoints Z.isClosed]
  have hi (Z : IrreducibleCloseds Y) : IsIrreducible (e ⁻¹' (Z : Set Y)) := by
    have hm : IsIrreducible (e '' (e ⁻¹' (Z : Set Y))) := by
      rw [← isIrreducible_iff_closure,recover]
      exact Z.isIrreducible
    refine ⟨Nonempty.of_image hm.1, ?_⟩
    intro U V hu hv
    obtain ⟨U,hU,rfl⟩ := he.isOpen_iff.mp hu
    obtain ⟨V,hV,rfl⟩ := he.isOpen_iff.mp hv
    rintro ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
    obtain ⟨_,⟨z,hz,rfl⟩,hzu,hzv⟩ := hm.2 U V hU hV
      ⟨_,⟨x,hx,rfl⟩,hxu⟩ ⟨_,⟨y,hy,rfl⟩,hyv⟩
    exact ⟨z,hz,hzu,hzv⟩
  let L (Z : IrreducibleCloseds Y) : IrreducibleCloseds X :=
    ⟨e ⁻¹' (Z : Set Y),hi Z,Z.isClosed.preimage he.continuous⟩
  apply le_antisymm he.topologicalKrullDim_le (krullDim_le_of_strictMono L ?_)
  intro Z W h
  refine lt_of_le_not_ge (Set.preimage_mono h.le) ?_
  intro h'
  have hp := closure_mono (Set.image_mono (f := e)
    (show e ⁻¹' (W : Set Y) ⊆ e ⁻¹' (Z : Set Y) from h'))
  rw [recover,recover] at hp
  exact h.not_ge hp

variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

theorem ambient_krull :
    @topologicalKrullDim (Points A) (pointTopology A) = topologicalKrullDim A.left := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  let _ := pointTopology A
  exact krull_closed_points (.induced _) (atPoint_range A)

def onSubscheme (Z : Subvar A.left) (x : pointsOn A Z) : Z.val.subscheme :=
  ⟨atPoint A x.val,x.property⟩

theorem onSubscheme_range (Z : Subvar A.left) :
    Set.range (onSubscheme A Z) = closedPoints Z.val.subscheme := by
  rw [← Z.val.subschemeι.isClosedEmbedding.preimage_closedPoints,← atPoint_range A]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩
  · rintro ⟨y,hy⟩
    have hm : atPoint A y ∈ (Z.val.support : Set A.left) := by
      rw [hy,← Z.val.range_subschemeι]
      exact mem_range_self x
    exact ⟨⟨y,hm⟩,Z.val.subschemeι.isClosedEmbedding.injective hy⟩

theorem subvar_krull (Z : Subvar A.left) :
    let _ := pointTopology A
    topologicalKrullDim (pointsOn A Z) = topologicalKrullDim Z.val.subscheme := by
  let _ := pointTopology A
  have := LocallyOfFiniteType.jacobsonSpace (Z.val.subschemeι ≫ A.hom)
  have he : Topology.IsInducing (atPoint A) := .induced _
  have hf : Topology.IsInducing (onSubscheme A Z) := by
    have h : Topology.IsInducing (Z.val.subschemeι ∘ onSubscheme A Z) :=
      he.comp Topology.IsInducing.subtypeVal
    exact Z.val.subschemeι.isClosedEmbedding.isInducing.of_comp_iff.mp h
  exact krull_closed_points hf (onSubscheme_range A Z)

variable {I : Type*} [Fintype I]

theorem coordinate_dimension (Z : Subvar A.left) (P : Points A → I → K)
    (hc : Bogomolov.projectivelyClosed P) (hn : ∀ p, P p ≠ 0)
    (ht : Bogomolov.zariski P = pointTopology A) :
    topologicalKrullDim Z.val.subscheme = Bogomolov.dimension P (pointsOn A Z) := by
  let _ := pointTopology A
  have hi := pointsOn_irreducible A Z
  have hz := pointsOn_closed A Z
  rw [← ht] at hi hz
  have h := Bogomolov.hilbert_krull hc hn hz hi
  unfold Bogomolov.subZariski at h
  rw [ht] at h
  rw [← subvar_krull A Z]
  exact h

theorem ambient_coordinate_dimension (P : Points A → I → K)
    (hc : Bogomolov.projectivelyClosed P) (hn : ∀ p, P p ≠ 0)
    (ht : Bogomolov.zariski P = pointTopology A) :
    topologicalKrullDim A.left = Bogomolov.dimension P univ := by
  have hi := ambient_irreducible A
  rw [← ht] at hi
  rw [← ambient_krull A,← ht]
  exact Bogomolov.hilbert_krull_univ hc hn hi

end SchemeBridge
end
