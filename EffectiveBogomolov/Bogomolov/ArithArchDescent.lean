import Bogomolov.ArithArchMinor
import Bogomolov.ArithChartDescent

/-! Descend all powers over one field containing a prescribed
finite tuple and fix one complex extension for each infinite place. -/
namespace Bogomolov
open NumberField IntermediateField
noncomputable section

variable {X I T F K L : Type*} [Field F] [Field K] [Field L] [Fintype I]
    {P : X → I → F} {σ : K →+* F} {τ : L →+* F}

def SeriesChart.extend (C : SeriesChart P σ) (e : K →+* L) (he : τ.comp e = σ) :
    SeriesChart P τ where
  basis := C.basis
  table i j := e (C.table i j)
  independent := C.independent
  member := C.member
  expand i := by
    rw [C.expand]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • C.basis j)
      (congrArg (fun v : K →+* F => v (C.table j i)) he.symm)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem arith_infinite_extension (K : IntermediateField ℚ F) (v : InfinitePlace K) :
    ∃ τ : F →+* ℂ, τ.comp (algebraMap K F) = v.embedding := by
  let _ := v.embedding.toAlgebra
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let f : F →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom,RingHom.ext (fun x => f.commutes x)⟩

variable [IsAlgClosed F] [Fintype T]

theorem arith_charts_with (P : X → I → F) (w : T → F) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧
      (∃ u : T → K, (algebraMap K F) ∘ u = w) ∧
      ∀ m : ℕ, Nonempty (SeriesChart (seriesPower P m) (algebraMap K F)) := by
  obtain ⟨K,⟨_⟩,hk⟩ := arith_series_charts P
  let L := K ⊔ fieldOfCoords w
  have hK : K ≤ L := le_sup_left
  have hw : fieldOfCoords w ≤ L := le_sup_right
  have : NumberField L := {}
  refine ⟨L,⟨inferInstance⟩,⟨fun i => inclusion hw (coords w i),rfl⟩,fun m => ?_⟩
  obtain ⟨C⟩ := hk m
  exact ⟨C.extend (inclusion hK).toRingHom rfl⟩

theorem arith_charts_pair {J : Type*} [Fintype J] (P : X → I → F) (Q : X → J → F) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧
      (∀ m : ℕ, Nonempty (SeriesChart (seriesPower P m) (algebraMap K F))) ∧
      ∀ m : ℕ, Nonempty (SeriesChart (seriesPower Q m) (algebraMap K F)) := by
  obtain ⟨K,⟨_⟩,hk⟩ := arith_series_charts P
  obtain ⟨L,⟨_⟩,hl⟩ := arith_series_charts Q
  let M := K ⊔ L
  have hK : K ≤ M := le_sup_left
  have hL : L ≤ M := le_sup_right
  have : NumberField M := {}
  exact ⟨M,⟨inferInstance⟩,fun m => ⟨(hk m).some.extend (inclusion hK).toRingHom rfl⟩,
    fun m => ⟨(hl m).some.extend (inclusion hL).toRingHom rfl⟩⟩

end
end Bogomolov
