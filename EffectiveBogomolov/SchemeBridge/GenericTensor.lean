import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct
import StacksFrontier.RingTheory.GeometricallyReduced.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct
noncomputable section
namespace SchemeBridge

/-- In characteristic zero the generic fibre of any reduced algebra
over a domain is reduced, even after extension to a larger field. -/
theorem reduced_generic_tensor (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    (F : Type*) [Field F] [Algebra R F] (hF : Function.Injective (algebraMap R F))
    (A : Type*) [CommRing A] [IsReduced A] [Algebra R A] :
    IsReduced (F ⊗[R] A) := by
  let L := FractionRing R
  let f : L →+* F := IsFractionRing.lift hF
  let : Algebra L F := f.toAlgebra
  have ht : IsScalarTower R L F :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hF r).symm
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (A ⊗[R] L) :=
    IsLocalization.tensor L R⁰
  have hred : IsReduced (L ⊗[R] A) :=
    isReduced_of_ringEquiv (Algebra.TensorProduct.comm R L A).toRingEquiv
      (isReduced_localization A (Algebra.algebraMapSubmonoid A R⁰) (A ⊗[R] L))
  exact isReduced_of_ringEquiv (Algebra.TensorProduct.cancelBaseChange R L L F A).symm.toRingEquiv
    (PerfectField.isReduced_tensorProduct L F (L ⊗[R] A))


universe u v w z

theorem reduced_factor {D : Type u} [CommRing D] [IsDomain D] [CharZero D]
    {F : Type v} [Field F] (a : D →+* F) (ha : Function.Injective a)
    {A : Type w} [CommRing A] [IsReduced A] (b : D →+* A)
    {R : Type z} [CommRing R] (f : F →+* R) (g : A →+* R)
    (h : ∀ x, f (a x) = g (b x)) :
    ∃ (S : Type (max v w)) (_ : CommRing S), IsReduced S ∧
      ∃ (i : F →+* S) (j : A →+* S) (π : S →+* R),
        (∀ x, i (a x) = j (b x)) ∧ (∀ x, π (i x) = f x) ∧ ∀ x, π (j x) = g x := by
  let : Algebra D F := a.toAlgebra
  let : Algebra D A := b.toAlgebra
  let : Algebra D R := (f.comp a).toAlgebra
  let f' : F →ₐ[D] R := { toRingHom := f, commutes' := fun _ => rfl }
  let g' : A →ₐ[D] R := { toRingHom := g, commutes' := fun x => (h x).symm }
  let i : F →ₐ[D] F ⊗[D] A := includeLeft
  let j : A →ₐ[D] F ⊗[D] A := includeRight
  let π : F ⊗[D] A →ₐ[D] R := Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all ..)
  refine ⟨F ⊗[D] A,inferInstance,reduced_generic_tensor D F ha A,
    i.toRingHom,j.toRingHom,π.toRingHom,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (i.commutes x).trans (j.commutes x).symm
  · change π (x ⊗ₜ[D] (1:A)) = f' x
    unfold π
    rw [lift_tmul,map_one,mul_one]
  · change π ((1:F) ⊗ₜ[D] x) = g' x
    unfold π
    rw [lift_tmul,map_one,one_mul]

open Polynomial

theorem reduced_specialization {k : Type u} [Field k] [CharZero k]
    {F : Type v} [Field F] [Algebra k F] {t : F} (ht : Transcendental k t)
    {A : Type w} [CommRing A] [IsReduced A] [Algebra k A] (y : A)
    {R : Type z} [CommRing R] (f : F →+* R) (g : A →+* R)
    (h : ∀ x : k, f (algebraMap k F x) = g (algebraMap k A x))
    (hy : f t = g y) :
    ∃ (S : Type (max v w)) (_ : CommRing S), IsReduced S ∧
      ∃ (i : F →+* S) (j : A →+* S) (π : S →+* R),
        (∀ x : k, i (algebraMap k F x) = j (algebraMap k A x)) ∧
        i t = j y ∧ (∀ x, π (i x) = f x) ∧ ∀ x, π (j x) = g x := by
  let a := (aeval t : k[X] →ₐ[k] F).toRingHom
  let b := (aeval y : k[X] →ₐ[k] A).toRingHom
  have he : f.comp a = g.comp b := by
    apply Polynomial.ringHom_ext
    · intro x
      simpa [a,b] using h x
    · simpa [a,b] using hy
  obtain ⟨S,r,red,i,j,π,hij,hf,hg⟩ := reduced_factor a
    (transcendental_iff_injective.mp ht) b f g (RingHom.congr_fun he)
  exact ⟨S,r,red,i,j,π,fun x => by simpa [a,b] using hij (C x),
    by simpa [a,b] using hij X,hf,hg⟩

end SchemeBridge
end
