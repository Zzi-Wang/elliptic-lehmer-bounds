import Bogomolov.ArithCut
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! Testing saturation on standard affine charts suffices. The exponents
of the coordinate powers need not be uniform in the generators. -/
namespace Bogomolov
open Filter MvPolynomial Set
open scoped Pointwise
noncomputable section
variable {I F : Type*} [Field F] [Finite I] {U V : Ideal (MvPolynomial I F)}

theorem all_large_forms_of_variable_powers
    (h : ∀ i : I, ∃ n : ℕ, (X i)^n ∈ U) :
    ∀ᶠ n in atTop, homogeneousSubmodule I F n ≤ U.restrictScalars F := by
  classical
  let _ := Fintype.ofFinite I
  choose d hd using h
  obtain ⟨M,hM⟩ := (Set.finite_range d).bddAbove
  filter_upwards [eventually_gt_atTop (Fintype.card I * M)] with n hn
  rw [← homogeneousSubmodule_one_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.span_pow,Submodule.span_le]
  intro q hq
  obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hq
  choose i hi using fun j => (show ∃ k, X k = f j from hf j)
  obtain ⟨k,hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card i
    (by rw [Fintype.card_fin];exact hn : Fintype.card I * M < Fintype.card (Fin n))
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ((hM (Set.mem_range_self k)).trans hk.le)
  have he : ∏ j ∈ s, f j = (X k)^(d k) := by
    rw [Finset.prod_congr rfl (show ∀ j ∈ s, f j = X k from fun j hj =>
      by rw [← hi j,(Finset.mem_filter.mp (hs hj)).2]),Finset.prod_const,hc]
  rw [← Finset.prod_sdiff (Finset.subset_univ s),he]
  exact U.mul_mem_left _ (hd k)

theorem gradedSaturation_of_variable_powers (h : U ≤ V)
    (hp : ∀ p ∈ V, ∀ d : ℕ, p.IsHomogeneous d → ∀ i : I, ∃ n : ℕ, X i ^ n * p ∈ U) :
    GradedSaturation U V := by
  refine ⟨h,fun p hp' d hd => ?_⟩
  have h₁ : ∀ i : I, ∃ n : ℕ, X i ^ n ∈ U.colon {p} := by
    intro i
    obtain ⟨n,hn⟩ := hp p hp' d hd i
    exact ⟨n,Submodule.mem_colon_singleton.mpr hn⟩
  filter_upwards [all_large_forms_of_variable_powers h₁] with n hn
  exact fun q hq => Submodule.mem_colon_singleton.mp (hn hq)


theorem gradedSaturation_of_generators {S : Set (MvPolynomial I F)}
    (h : U ≤ Ideal.span S)
    (hp : ∀ p ∈ S, ∀ i : I, ∃ n : ℕ, X i ^ n * p ∈ U) :
    GradedSaturation U (Ideal.span S) := by
  apply gradedSaturation_of_variable_powers h
  intro p hpm d hd i
  clear hd d
  induction hpm using Submodule.span_induction with
  | mem p h => exact hp _ h i
  | zero => exact ⟨0,by rw [mul_zero]; exact U.zero_mem⟩
  | add p q _ _ h₁ h₂ =>
    obtain ⟨m,hm⟩ := h₁
    obtain ⟨n,hn⟩ := h₂
    refine ⟨m+n,?_⟩
    rw [mul_add]
    apply U.add_mem
    · rw [Nat.add_comm,pow_add,mul_assoc]
      exact U.mul_mem_left _ hm
    · rw [pow_add,mul_assoc]
      exact U.mul_mem_left _ hn
  | smul c p _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,by rw [smul_eq_mul,mul_left_comm]; exact U.mul_mem_left c hn⟩

end
end Bogomolov
