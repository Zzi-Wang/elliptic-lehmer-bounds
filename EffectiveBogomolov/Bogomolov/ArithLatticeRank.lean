import Bogomolov.ArithLocalLattice
import Bogomolov.ArithDyadicVolume
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Passing from integral lattice ranks to dimensions over a number
field, and then to dimensions over the algebraic closure. -/
namespace Bogomolov
open Module Set
noncomputable section

variable {K F M J : Type*} [Field K] [NumberField K] [Fintype J]

theorem arith_integral_rank_le [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (U : Submodule K (J → K)) (f : M →ₗ[ℤ] (J → K))
    (hi : Function.Injective f) (hf : ∀ x, f x ∈ U) :
    finrank ℤ M ≤ finrank ℚ K * finrank K U := by
  let b := finBasis ℤ M
  have he := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hi)
  have he' := (LinearIndependent.iff_fractionRing ℤ ℚ).mp he
  have : Module.Finite ℚ (U.restrictScalars ℚ) :=
    (show Module.Finite ℚ U from Module.Finite.trans K U)
  have h := (he'.codRestrict (U.restrictScalars ℚ) (fun i => hf (b i))).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  rw [Module.finrank_mul_finrank]
  exact h

variable {X I : Type*} [Field F] [Fintype I] {P : X → I → F}
    {σ : K →+* F} (C : SeriesChart P σ)

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_independent {L : Type*} {x : L → Fin (arithRank P) → K}
    (hx : LinearIndependent K x) : LinearIndependent F (C.section ∘ x) := by
  let _ : Algebra K F := σ.toAlgebra
  have ht := (linearIndependent_algebraMap_comp_iff (S := F)).mpr hx
  have hf : Function.Injective (Fintype.linearCombination F C.basis) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp C.independent
  exact ht.map' (Fintype.linearCombination F C.basis) (LinearMap.ker_eq_bot.mpr hf)

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_zero : C.section 0 = 0 := by simp [SeriesChart.section]

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_ne {x : Fin (arithRank P) → K} (hx : x ≠ 0) :
    C.section x ≠ 0 := by
  intro h
  have hl : Fintype.linearCombination F C.basis (σ ∘ x) =
      Fintype.linearCombination F C.basis 0 := h.trans (map_zero _).symm
  have he := linearIndependent_iff_injective_fintypeLinearCombination.mp C.independent hl
  apply hx
  funext i
  exact σ.injective ((congrFun he i).trans (map_zero _).symm)

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_add (x y : Fin (arithRank P) → K) :
    C.section (x+y) = C.section x + C.section y := by
  simp only [SeriesChart.section,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_smul (x : Fin (arithRank P) → K) (c : K) :
    C.section (c • x) = σ c • C.section x := by
  simp only [SeriesChart.section,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_span {W : Submodule F (X → F)}
    {S : Set (Fin (arithRank P) → K)} (h : ∀ x ∈ S, C.section x ∈ W) :
    ∀ x ∈ Submodule.span K S, C.section x ∈ W := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hh => exact h _ hh
  | zero => rw [C.section_zero];exact W.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [C.section_add];exact W.add_mem h₁ h₂
  | smul c _ _ ih => rw [C.section_smul];exact W.smul_mem _ ih

omit [NumberField K] [Fintype I] in
theorem SeriesChart.section_rank (U : Submodule K (Fin (arithRank P) → K))
    {W : Submodule F (X → F)} [Module.Finite F W] (h : ∀ x ∈ U, C.section x ∈ W) :
    finrank K U ≤ finrank F W := by
  have he := C.section_independent (basis_vectors_independent U (finBasis K U))
  have h₁ := (he.codRestrict W (fun i => h _ (finBasis K U i).prop)).fintype_card_le_finrank
  rwa [Fintype.card_fin] at h₁

end
end Bogomolov
