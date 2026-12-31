import Bogomolov.GenericDifferential
import Mathlib.Algebra.DualNumber
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Localization.FractionRing

/-! Extending dual-number tangent vectors at a generic point. A prescribed
jet on any ring of functions extends to a section over a characteristic
zero field as soon as the jet annihilates every relation at that point. -/
namespace Bogomolov
open Filter TrivSqZeroExt
open scoped nonZeroDivisors
noncomputable section

variable {R B K : Type*} [CommRing R] [CommRing B] [Field K] [CharZero K]

theorem geo_formally_smooth_of_injective [IsDomain R] [Algebra R K]
    (h : Function.Injective (algebraMap R K)) : Algebra.FormallySmooth R K := by
  let L := FractionRing R
  let j : L →+* K := IsFractionRing.lift h
  let _ : Algebra L K := j.toAlgebra
  have : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq
    fun r => (IsFractionRing.lift_algebraMap h r).symm
  have : CharZero L := j.charZero
  have : Algebra.FormallySmooth R L := Algebra.FormallySmooth.of_isLocalization R⁰
  have := field_formally_smooth L K
  exact Algebra.FormallySmooth.comp R L K

private theorem geo_lift_injective [IsDomain R] (j : R →+* K) (hj : Function.Injective j)
    (u : R →+* B) (π : B →+* K) (hs : Function.Surjective π)
    (hn : IsNilpotent π.ker) (hc : ∀ r, π (u r) = j r) :
    ∃ δ : K →+* B, (∀ x, π (δ x) = x) ∧ ∀ r, δ (j r) = u r := by
  let _ : Algebra R K := j.toAlgebra
  let _ : Algebra R B := u.toAlgebra
  have : Algebra.FormallySmooth R K := geo_formally_smooth_of_injective (R := R) (K := K) hj
  let p : B →ₐ[R] K := { π with commutes' := hc }
  let d := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) p hs hn
  exact ⟨d.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ p hs hn, d.commutes⟩

theorem geo_lift (j : R →+* K) (u : R →+* B) (π : B →+* K)
    (hs : Function.Surjective π) (hn : IsNilpotent π.ker) (hc : ∀ r, π (u r) = j r)
    (hr : ∀ r, j r = 0 → u r = 0) :
    ∃ δ : K →+* B, (∀ x, π (δ x) = x) ∧ ∀ r, δ (j r) = u r := by
  have : IsDomain (R ⧸ j.ker) := Function.Injective.isDomain _ j.kerLift_injective
  let v := Ideal.Quotient.lift j.ker u hr
  have hq : ∀ x, π (v x) = j.kerLift x := by
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hc r
  obtain ⟨δ,hδ,he⟩ := geo_lift_injective j.kerLift j.kerLift_injective v π hs hn hq
  exact ⟨δ,hδ,fun r => he (Ideal.Quotient.mk j.ker r)⟩

variable {Y F : Type*} [Field F]

def jetResidue (l : Filter Y) :
    l.Germ (DualNumber F) →+* l.Germ F where
  toFun := Germ.map TrivSqZeroExt.fst
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl
  map_mul' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl

theorem jetResidue_surjective (l : Filter Y) :
    Function.Surjective (jetResidue (F := F) l) := by
  intro f
  induction f using Germ.inductionOn with
  | h f => exact ⟨Germ.ofFun (fun y => (inl (f y) : DualNumber F)),rfl⟩

theorem jetResidue_nilpotent (l : Filter Y) : IsNilpotent (jetResidue (F := F) l).ker := by
  refine ⟨2,?_⟩
  change (jetResidue (F := F) l).ker ^ (2:ℕ) = (⊥ : Ideal (l.Germ (DualNumber F)))
  refine (pow_two ((jetResidue (F := F) l).ker)).trans ?_
  apply bot_unique
  rw [Ideal.mul_le]
  intro x
  induction x using Germ.inductionOn with
  | h x =>
    intro hx y
    induction y using Germ.inductionOn with
    | h y =>
      intro hy
      change Germ.ofFun (l := l) (fun i => (x i).fst) = Germ.ofFun (fun _ => 0) at hx
      change Germ.ofFun (l := l) (fun i => (y i).fst) = Germ.ofFun (fun _ => 0) at hy
      change Germ.ofFun (l := l) (fun i => x i * y i) = Germ.ofFun (fun _ => 0)
      rw [Germ.coe_eq] at hx hy ⊢
      filter_upwards [hx,hy] with i hi hi'
      apply TrivSqZeroExt.ext
      · rw [fst_mul,hi,zero_mul,fst_zero]
      · rw [DualNumber.snd_mul,hi,hi',zero_mul,mul_zero,add_zero,snd_zero]

theorem geo_jet_lift [CharZero F] (l : Ultrafilter Y) (j : R →+* Germ (l : Filter Y) F)
    (u : R →+* Germ (l : Filter Y) (DualNumber F))
    (hc : ∀ r, jetResidue _ (u r) = j r)
    (hr : ∀ r, j r = 0 → u r = 0) :
    ∃ δ : Germ (l : Filter Y) F →+* Germ (l : Filter Y) (DualNumber F),
      (∀ x, jetResidue _ (δ x) = x) ∧ ∀ r, δ (j r) = u r := by
  let c : F →+* Germ (l : Filter Y) F :=
    (Germ.coeRingHom _).comp (Pi.constRingHom _ _)
  let _ := c.toAlgebra
  have : CharZero (Germ (l : Filter Y) F) := charZero_of_injective_algebraMap
    (R := F) c.injective
  exact geo_lift j u (jetResidue _) (jetResidue_surjective _) (jetResidue_nilpotent _) hc hr

end
end Bogomolov
