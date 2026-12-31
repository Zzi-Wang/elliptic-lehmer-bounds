import Bogomolov.HilbertRank

/-! Countably many projective points detect the restrictions of all
homogeneous forms. Avoiding these points gives a regular hyperplane
even when the variety is reducible. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I A F : Type*} [Field F] [Fintype I] (P : A → I → F)

theorem finite_form_tests (n : ℕ) :
    ∃ T : Set A, T.Finite ∧ ∀ f : MvPolynomial I F, f.IsHomogeneous n →
      (∀ x ∈ T, eval (P x) f = 0) → ∀ y, eval (P y) f = 0 := by
  let W := evaluationSpace P n
  obtain ⟨b,hb⟩ := basis_from_span W (fun x => veronese n (P x)) rfl
  choose u hu using hb
  refine ⟨range u,finite_range _,fun f hf h y => ?_⟩
  obtain ⟨L,hL⟩ := show restrictForms P univ n ⟨f,hf⟩ ∈
    LinearMap.range (restrictTensors P univ n) from by
      rw [← restrict_range]
      exact LinearMap.mem_range_self _ _
  have h0 (z : A) : L (veronese n (P z)) = eval (P z) f :=
    (congrFun hL ⟨z,mem_univ _⟩).trans (restrictForms_apply P univ n ⟨f,hf⟩ _)
  have hz : L.comp W.subtype = 0 := by
    apply b.ext
    intro i
    change L (b i).val = 0
    rw [hu,h0,h _ (mem_range_self _)]
  rw [← h0]
  exact LinearMap.congr_fun hz (⟨veronese n (P y),Submodule.subset_span (mem_range_self y)⟩ : W)

theorem countable_form_tests :
    ∃ T : Set A, T.Countable ∧ ∀ d, ∀ f : MvPolynomial I F, f.IsHomogeneous d →
      (∀ x ∈ T, eval (P x) f = 0) → ∀ y, eval (P y) f = 0 := by
  choose T ht hv using finite_form_tests P
  exact ⟨⋃ n, T n,countable_iUnion fun n => (ht n).countable,
    fun n f hf h => hv n f hf fun x hx => h x (mem_iUnion.mpr ⟨n,hx⟩)⟩

theorem countable_hyperplane_tests (S : Set A) :
    ∃ T : Set S, T.Countable ∧ ∀ f : MvPolynomial I F, f.IsHomogeneous 1 →
      (∀ x ∈ T, eval (P x) f ≠ 0) → (locusIdeal P S).colon {f} = locusIdeal P S := by
  obtain ⟨T,ht,hT⟩ := countable_form_tests (fun x : S => P x)
  refine ⟨T,ht,fun f hf he => le_antisymm ?_ (fun _ ha =>
    Submodule.mem_colon_singleton.mpr ((locusIdeal P S).mul_mem_right f ha))⟩
  intro a ha
  have hU := locus_homogeneous P S
  apply (mem_iff_homogeneousComponent_mem hU a).mpr
  intro n
  let b := homogeneousComponent n a
  have hb : b.IsHomogeneous n := homogeneousComponent_isHomogeneous ..
  have hm : b*f ∈ locusIdeal P S := Submodule.mem_colon_singleton.mp
    (homogeneousComponent_mem_of_mem (homogeneous_colon hU hf) ha n)
  refine Ideal.subset_span ⟨⟨n,hb⟩,hT n b hb (fun x hx => ?_)⟩
  have h := locus_eval P hm x.prop
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (he _ hx)

end
end Bogomolov

