import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.Irreducible
open CategoryTheory AlgebraicGeometry Set
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

abbrev Points := Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ A)

/-- Actual rational points with their group law from the group scheme. -/
@[instance_reducible] def pointGroup : AddCommGroup (Points A) := by
  let _ : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  exact inferInstanceAs (AddCommGroup (Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ A)))

def asSection : Points A ≃ {p : Spec (.of K) ⟶ A.left // p ≫ A.hom = 𝟙 _} where
  toFun p := ⟨p.toMul.left,Over.w p.toMul⟩
  invFun p := Additive.ofMul (Over.homMk p.1 p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def closedEquiv : Points A ≃ closedPoints A.left :=
  (asSection A).trans (pointEquivClosedPoint A.hom)

def atPoint (p : Points A) : A.left := (closedEquiv A p).val

@[instance_reducible] def pointTopology : TopologicalSpace (Points A) :=
  TopologicalSpace.induced (atPoint A) inferInstance

theorem atPoint_injective : Function.Injective (atPoint A) :=
  Subtype.val_injective.comp (closedEquiv A).injective

theorem atPoint_range : Set.range (atPoint A) = closedPoints A.left := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact (closedEquiv A p).prop
  · intro hx
    obtain ⟨p,hp⟩ := (closedEquiv A).surjective ⟨x,hx⟩
    exact ⟨p,congrArg Subtype.val hp⟩

theorem atPoint_dense : DenseRange (atPoint A) := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  change Dense (Set.range (atPoint A))
  rw [dense_iff_closure_eq,atPoint_range,closure_closedPoints]

theorem dense_on_scheme (S : Set (Points A)) :
    @Dense _ (pointTopology A) S ↔ Dense (atPoint A '' S) := by
  let _ := pointTopology A
  have hi : Topology.IsInducing (atPoint A) := .induced _
  exact ⟨(atPoint_dense A).dense_image hi.continuous,
    fun h => hi.dense_iff.mpr fun _ => h _⟩

theorem recover_closed {Z : Set A.left} (hz : IsClosed Z) :
    closure (atPoint A '' (atPoint A ⁻¹' Z)) = Z := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  rw [Set.image_preimage_eq_inter_range,atPoint_range,closure_inter_closedPoints hz]

theorem preimage_reflects_inclusion {Z W : Set A.left} (hz : IsClosed Z) (hw : IsClosed W) :
    (atPoint A ⁻¹' Z) ⊆ (atPoint A ⁻¹' W) ↔ Z ⊆ W := by
  refine ⟨fun h => ?_,fun h => preimage_mono h⟩
  have h' := closure_mono (Set.image_mono (f := atPoint A) h)
  rwa [recover_closed A hz,recover_closed A hw] at h'

theorem point_irreducible {Z : Set A.left} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    @IsIrreducible _ (pointTopology A) (atPoint A ⁻¹' Z) := by
  let _ := pointTopology A
  have hj : Topology.IsInducing (atPoint A) := .induced _
  have him : IsIrreducible (atPoint A '' (atPoint A ⁻¹' Z)) := by
    rw [← isIrreducible_iff_closure,recover_closed A hz]
    exact hi
  refine ⟨Set.Nonempty.of_image him.1, ?_⟩
  intro U V hu hv
  obtain ⟨U,hu₁,rfl⟩ := hj.isOpen_iff.mp hu
  obtain ⟨V,hv₁,rfl⟩ := hj.isOpen_iff.mp hv
  rintro ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
  obtain ⟨_,⟨z,hz',rfl⟩,hzu,hzv⟩ := him.2 U V hu₁ hv₁
    ⟨_,⟨x,hx,rfl⟩,hxu⟩ ⟨_,⟨y,hy,rfl⟩,hyv⟩
  exact ⟨z,hz',hzu,hzv⟩

theorem ambient_irreducible : @IsIrreducible _ (pointTopology A) Set.univ := by
  have : AlgebraicGeometry.IsIntegral A.left := (inferInstance : IsVariety K A.hom).toIsIntegral
  exact point_irreducible A isClosed_univ (IrreducibleSpace.isIrreducible_univ _)

end SchemeBridge
end
