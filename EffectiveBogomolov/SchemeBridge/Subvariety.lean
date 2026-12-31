import SchemeBridge.Points
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Mathlib.Topology.KrullDimension
import Bogomolov.Transversality

open CategoryTheory AlgebraicGeometry Set
open scoped MonObj Pointwise
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

/-- A closed integral subscheme, represented by its actual ideal sheaf. -/
def Subvar (Y : Scheme.{u}) := {I : Y.IdealSheafData // AlgebraicGeometry.IsIntegral I.subscheme}

def pointsOn (Z : Subvar A.left) := (atPoint A) ⁻¹' (Z.val.support : Set A.left)

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] in
theorem integral_support (Z : Subvar A.left) : IsIrreducible (Z.val.support : Set A.left) := by
  have : AlgebraicGeometry.IsIntegral Z.val.subscheme := Z.prop
  rw [← Z.val.range_subschemeι, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ Z.val.subschemeι.continuous.continuousOn

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] in
theorem subvar_ext {Z W : Subvar A.left} (h : Z.val.support = W.val.support) : Z = W := by
  have : AlgebraicGeometry.IsIntegral Z.val.subscheme := Z.prop
  have : AlgebraicGeometry.IsIntegral W.val.subscheme := W.prop
  exact Subtype.ext ((Z.val.eq_vanishingIdeal_of_isReduced_subscheme _ h).trans
    (W.val.eq_vanishingIdeal_of_isReduced_subscheme _ rfl).symm)

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] in
theorem subvar_of_closed {Z : Set A.left} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ W : Subvar A.left, (W.val.support : Set A.left) = Z := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z,hz⟩ : TopologicalSpace.Closeds A.left)
  have he : (I.support : Set A.left) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := by
    change IrreducibleSpace (I.support : Set A.left)
    rw [he]
    exact Subtype.irreducibleSpace hi
  have : AlgebraicGeometry.IsReduced I.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  exact ⟨⟨I,isIntegral_of_irreducibleSpace_of_isReduced _⟩,he⟩

theorem pointsOn_irreducible (Z : Subvar A.left) :
    @IsIrreducible _ (pointTopology A) (pointsOn A Z) :=
  point_irreducible A Z.val.support.isClosed (integral_support A Z)

theorem pointsOn_closed (Z : Subvar A.left) : @IsClosed _ (pointTopology A) (pointsOn A Z) := by
  let _ := pointTopology A
  have h : Topology.IsInducing (atPoint A) := .induced _
  exact Z.val.support.isClosed.preimage h.continuous

theorem pointsOn_subset {Z W : Subvar A.left} :
    pointsOn A Z ⊆ pointsOn A W ↔ Z.val.support ≤ W.val.support :=
  preimage_reflects_inclusion A Z.val.support.isClosed W.val.support.isClosed

theorem pointsOn_injective : Function.Injective (pointsOn A) := by
  intro Z W h
  apply subvar_ext A
  exact le_antisymm ((pointsOn_subset A).mp h.subset) ((pointsOn_subset A).mp h.symm.subset)

theorem pointsOn_surjective {S : Set (Points A)} (hc : @IsClosed _ (pointTopology A) S)
    (hi : @IsIrreducible _ (pointTopology A) S) :
    ∃ Z : Subvar A.left, pointsOn A Z = S := by
  let _ := pointTopology A
  have h : Topology.IsInducing (atPoint A) := .induced _
  have hir := (hi.image (atPoint A) h.continuous.continuousOn).closure
  obtain ⟨Z,hz⟩ := subvar_of_closed A isClosed_closure hir
  refine ⟨Z,?_⟩
  rw [pointsOn,hz,← h.closure_eq_preimage_closure_image,hc.closure_eq]

theorem dense_on_subvar (Z : Subvar A.left) (S : Set (pointsOn A Z)) :
    let _ := pointTopology A
    Dense S ↔ closure ((fun x : pointsOn A Z => atPoint A x.val) '' S) =
      (Z.val.support : Set A.left) := by
  let _ := pointTopology A
  let e := fun x : pointsOn A Z => atPoint A x.val
  have h : Topology.IsInducing (atPoint A) := .induced _
  have he : Topology.IsInducing e := h.comp Topology.IsInducing.subtypeVal
  have hr : closure (Set.range e) = (Z.val.support : Set A.left) := by
    change closure (Set.range (atPoint A ∘ (Subtype.val : pointsOn A Z → Points A))) = _
    rw [Set.range_comp,Subtype.range_coe]
    exact recover_closed A Z.val.support.isClosed
  constructor
  · intro hd
    rw [← hr]
    apply le_antisymm (closure_mono (Set.image_subset_range _ _))
    exact closure_minimal (by rintro _ ⟨x,rfl⟩; exact he.dense_iff.mp hd x) isClosed_closure
  · intro hd
    rw [he.dense_iff]
    intro x
    change closure (e '' S) = _ at hd
    rw [hd]
    exact x.prop

end SchemeBridge
end
