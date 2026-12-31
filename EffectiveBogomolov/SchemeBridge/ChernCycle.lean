import SchemeBridge.ProductCycle
import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.ClassRule
open CategoryTheory AlgebraicGeometry Stacks.Chow
open scoped MonObj MonoidalCategory TensorProduct
noncomputable section
universe u
namespace SchemeBridge

/-- Invertible modules without any positivity requirement. -/
abbrev Line (X : Scheme.{u}) := {L : X.Modules //
  AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L}

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]

def pullLine (f : X ⟶ Y) (L : Line Y) : Line X := by
  have hL := L.prop
  exact ⟨(Scheme.Modules.pullback f).obj L.val, isInvertible_presheaf_modulePullback L.val f⟩

/-- Intersection with the cycle of a chosen meromorphic section on each
integral component. The class of this cycle is c₁(L) capped with the input. -/
def cutCycle (L : Line X) (k : ℤ) : cyclesAt p (k+1) →+ cyclesAt p k :=
  let _ := L.prop
  (firstChernCapRule (fieldChowSituation K) p k
    (firstChernComponentCycleRule (fieldChowSituation K) p k L.val)).extendCycleGroup

theorem cutCycle_class (L : Line X) (k : ℤ) (c : cyclesAt p (k+1)) :
    let _ := L.prop
    (QuotientAddGroup.mk (cutCycle p L k c) : chowGroup (fieldChowSituation K) p k) =
      firstChernClassCapOfInvertible (fieldChowSituation K) p k L.val c := by
  rfl

def cutPower (L : Line X) (k : ℤ) :
    (n : ℕ) → (cyclesAt p (k+n) →+ cyclesAt p k)
  | 0 => by
    rw [Nat.cast_zero,add_zero]
    exact AddMonoidHom.id _
  | n+1 => by
    rw [Nat.cast_succ,← add_assoc]
    exact (cutPower L k n).comp (cutCycle p L (k+n))

def crossCycle (a b s : X ⟶ Y) (L : Line Y) (k : ℤ) :
    cyclesAt p (k+1) →+ cyclesAt p k :=
  cutCycle p (pullLine s L) k - cutCycle p (pullLine a L) k - cutCycle p (pullLine b L) k

theorem crossCycle_apply (a b s : X ⟶ Y) (L : Line Y) (k : ℤ) (c : cyclesAt p (k+1)) :
    crossCycle p a b s L k c = cutCycle p (pullLine s L) k c -
      cutCycle p (pullLine a L) k c - cutCycle p (pullLine b L) k c := rfl

variable {A : Over (Spec (.of K))} [GrpObj A]
def Polarization.line (L : Polarization A) : Line A.left :=
  ⟨L.bundle,Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible⟩

end SchemeBridge
end
