import SchemeBridge.Dimension
open CategoryTheory AlgebraicGeometry Set TopologicalSpace Order
open scoped MonObj Pointwise ENat
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

def containedIn (X Z : Subvar A.left) : Prop := X.val.support ≤ Z.val.support
def proper (Z : Subvar A.left) : Prop := (Z.val.support : Set A.left) ≠ univ
def Obstructions (X : Subvar A.left) := {Y : Subvar A.left // containedIn A X Y ∧ proper A Y}

theorem pointsOn_proper_iff (Z : Subvar A.left) :
    pointsOn A Z ≠ univ ↔ proper A Z := by
  apply not_congr
  constructor
  · intro h
    have he := recover_closed A Z.val.support.isClosed
    rw [show atPoint A ⁻¹' (Z.val.support : Set A.left) = univ from h,image_univ] at he
    exact he.symm.trans (atPoint_dense A).closure_eq
  · intro h
    rw [pointsOn,h,preimage_univ]

def underlyingMap (Z : Subvar A.left) (x : pointsOn A Z) : A.left :=
  atPoint A x.val

def schemeMinimum (Z : Subvar A.left) (h : Points A → ℝ) :=
  sInf {t : ℝ | closure (underlyingMap A Z '' {x : pointsOn A Z | h x ≤ t}) =
    (Z.val.support : Set A.left)}

attribute [local instance] pointGroup

def schemeTransverse (Z : Subvar A.left) : Prop :=
  Dense (atPoint A '' (AddSubgroup.closure (pointsOn A Z - pointsOn A Z) : Set (Points A)))

variable {I : Type*} [Fintype I] {P : Points A → I → K}

omit [Fintype I] in
theorem pointsOn_integral (ht : Bogomolov.zariski P = pointTopology A)
    (Z : Subvar A.left) (hz : proper A Z) :
    Bogomolov.IntegralProper P (pointsOn A Z) :=
  ⟨by rw [ht];exact pointsOn_closed A Z, by rw [ht];exact pointsOn_irreducible A Z,
    (pointsOn_proper_iff A Z).mpr hz⟩

omit [Fintype I] in
theorem scheme_transverse_iff (ht : Bogomolov.zariski P = pointTopology A)
    (Z : Subvar A.left) :
    schemeTransverse A Z ↔ Bogomolov.transverse P (pointsOn A Z) := by
  unfold Bogomolov.transverse
  rw [ht,dense_on_scheme]
  rfl

def obstructionEquiv (ht : Bogomolov.zariski P = pointTopology A) (X : Subvar A.left) :
    Obstructions A X ≃ Bogomolov.candidates P (pointsOn A X) :=
  Equiv.ofBijective (fun Y => ⟨pointsOn A Y.val, (pointsOn_subset A).mpr Y.property.1,
    pointsOn_integral A ht _ Y.property.2⟩) (by
    constructor
    · intro Y Z h
      exact Subtype.ext (pointsOn_injective A (congrArg Subtype.val h))
    · intro Z
      have hc := Z.prop.2.closed
      have hi := Z.prop.2.integral
      rw [ht] at hc hi
      obtain ⟨Y,hy⟩ := pointsOn_surjective A hc hi
      refine ⟨⟨Y, (pointsOn_subset A).mp ?_,(pointsOn_proper_iff A _).mp ?_⟩,Subtype.ext hy⟩
      · rw [hy];exact Z.prop.1
      · rw [hy];exact Z.prop.2.proper)

omit [Fintype I] in
theorem scheme_minimum_eq (ht : Bogomolov.zariski P = pointTopology A)
    (Z : Subvar A.left) (h : Points A → ℝ) :
    schemeMinimum A Z h = @Bogomolov.essential _ (Bogomolov.subZariski P (pointsOn A Z))
      (fun x : pointsOn A Z => h x) := by
  let _ := pointTopology A
  unfold schemeMinimum Bogomolov.essential Bogomolov.subZariski underlyingMap
  rw [ht]
  congr 1
  ext t
  exact (dense_on_subvar A Z _).symm

theorem scheme_difference_dense (H : Bogomolov.PolarizedModel P)
    (ht : Bogomolov.zariski P = pointTopology A) (Z : Subvar A.left)
    (hz : proper A Z) (htr : schemeTransverse A Z) :
    Dense (atPoint A '' Set.range (fun z : Fin (Bogomolov.ambientDim P) →
        pointsOn A Z × pointsOn A Z => ∑ i, ((z i).1.val - (z i).2.val))) := by
  have h := Bogomolov.sums_dense H (pointsOn_integral A ht Z hz)
    ((scheme_transverse_iff A ht Z).mp htr)
  rw [ht,Bogomolov.sums_representation] at h
  exact (dense_on_scheme A _).mp h

end SchemeBridge
end
