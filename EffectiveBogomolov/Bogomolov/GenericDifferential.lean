import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Pullback of a rational differential along any dominant map in
characteristic zero, expressed on the extension of function fields. -/
namespace Bogomolov
open Module TensorProduct
noncomputable section
variable (R K L : Type*) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra K L]

theorem field_formally_smooth : Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

variable [Algebra R K] [Algebra R L] [IsScalarTower R K L]

theorem differential_base_injective :
    Function.Injective (KaehlerDifferential.mapBaseChange R K L) := by
  have := field_formally_smooth K L
  have hz : Subsingleton (Algebra.H1Cotangent K L) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R K L x).mp hx
  rw [Subsingleton.elim y 0,map_zero]

theorem differential_injective :
    Function.Injective (KaehlerDifferential.map R R K L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz : (1:L) ⊗ₜ[K] x = 0 := by
    apply differential_base_injective R K L
    rw [KaehlerDifferential.mapBaseChange_tmul,hx,smul_zero,map_zero]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  have he := congrArg ((TensorProduct.lid K (KaehlerDifferential R K)).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id : KaehlerDifferential R K →ₗ[K] _))) hz
  simpa [hf] using he

theorem differential_nonzero {ω : KaehlerDifferential R K} (h : ω ≠ 0) :
    KaehlerDifferential.map R R K L ω ≠ 0 :=
  (map_ne_zero_iff _ (differential_injective R K L)).mpr h

end
end Bogomolov
