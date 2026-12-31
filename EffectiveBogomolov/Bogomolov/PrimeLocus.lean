import Bogomolov.HilbertRank
import Mathlib.Topology.KrullDimension

/-! Projective Nullstellensatz for homogeneous prime ideals containing
the ideal of the ambient projective model. -/
namespace Bogomolov
open MvPolynomial Set
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {A I F : Type*} [Field F] (P : A → I → F)
    (U : Ideal (MvPolynomial I F))

def vanishingSet : Set A := {x | ∀ f ∈ U, eval (P x) f = 0}

theorem vanish_homogeneous_iff (x : I → F)
    (hU : U.IsHomogeneous (homogeneousSubmodule I F)) :
    (∀ f ∈ U, eval x f = 0) ↔
      ∀ n, ∀ f : MvPolynomial I F, f.IsHomogeneous n → f ∈ U → eval x f = 0 := by
  refine ⟨fun h _ f _ hf => h f hf,fun h f hf => ?_⟩
  have hh (n : ℕ) : eval x (homogeneousComponent n f) = 0 :=
    h n _ (homogeneousComponent_isHomogeneous ..) (homogeneousComponent_mem_of_mem hU hf n)
  rw [← sum_homogeneousComponent f,map_sum]
  exact Finset.sum_eq_zero fun i _ => hh i

theorem vanishingSet_closed (hU : U.IsHomogeneous (homogeneousSubmodule I F)) :
    @IsClosed _ (zariski P) (vanishingSet P U) := by
  let _ := zariski P
  apply isOpen_compl_iff.mp
  intro x hx
  change ¬ (∀ f ∈ U, eval (P x) f = 0) at hx
  rw [vanish_homogeneous_iff U (P x) hU] at hx
  push Not at hx
  obtain ⟨n,f,hf,hu,hx⟩ := hx
  exact ⟨n,f,hf,hx,fun _ h h' => h (h' f hu)⟩

theorem ideal_in_vanishingSet (hU : U.IsHomogeneous (homogeneousSubmodule I F)) :
    U ≤ locusIdeal P (vanishingSet P U) := by
  intro p hp
  apply (mem_iff_homogeneousComponent_mem (locus_homogeneous P _) _).mpr
  intro n
  exact Ideal.subset_span ⟨⟨n,homogeneousComponent_isHomogeneous ..⟩,
    fun y => y.property _ (homogeneousComponent_mem_of_mem hU hp _)⟩

theorem vanishingSet_locus {S : Set A} (hc : @IsClosed _ (zariski P) S) :
    vanishingSet P (locusIdeal P S) = S := by
  ext x
  refine ⟨fun hx => ?_,fun hx _ hf => locus_eval P hf hx⟩
  by_contra h
  obtain ⟨_,f,_,hf,he⟩ := separate_form P hc h
  exact he (hx f hf)

variable [Finite I] [IsAlgClosed F]

theorem prime_locus (hc : projectivelyClosed P) (hU : U.IsHomogeneous (homogeneousSubmodule I F))
    (hp : U.IsPrime) (hamb : locusIdeal P univ ≤ U) {i : I} (hi : X i ∉ U) :
    locusIdeal P (vanishingSet P U) = U := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (ideal_in_vanishingSet P U hU)
  rintro f ⟨⟨d,hd⟩,hf⟩
  suffices h : X i * f ∈ U from (hp.mem_or_mem h).resolve_left hi
  rw [← hp.radical,← vanishingIdeal_zeroLocus_eq_radical (K := F),mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval,map_mul,eval_X]
  by_cases h : z = 0
  · simp [h]
  have he (p) (hm : p ∈ U) : eval z p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hz p hm
  obtain ⟨x,c,hc',rfl⟩ := hc z h (by
    rintro p ⟨hp',hy⟩
    exact he p (hamb (Ideal.subset_span ⟨hp',fun y => hy y⟩)))
  have hx : x ∈ vanishingSet P U := by
    apply (vanish_homogeneous_iff U (P x) hU).mpr
    intro n p hn hU'
    have ht := he p hU'
    rw [hn.eval_smul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hc')
  rw [hd.eval_smul,hf ⟨x,hx⟩,mul_zero,mul_zero]

omit [Finite I] [IsAlgClosed F] in
theorem irreducible_of_locus_prime {S : Set A} (hp : (locusIdeal P S).IsPrime) :
    @IsIrreducible _ (zariski P) S := by
  constructor
  · by_contra h
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨⟨0,isHomogeneous_one I F⟩,fun y => (h ⟨y,y.prop⟩).elim⟩
  · rintro A₁ A₂ h₁ h₂ ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    obtain ⟨d,f,hf,he,hU⟩ := h₁ x hx'
    obtain ⟨e,g,hg,hg',hV⟩ := h₂ y hy'
    by_contra none
    have hprod : f*g ∈ locusIdeal P S := by
      refine Ideal.subset_span ⟨⟨d+e,hf.mul hg⟩,fun z => ?_⟩
      by_contra hz
      rw [map_mul] at hz
      exact none ⟨z,z.prop,hU _ (left_ne_zero_of_mul hz),hV _ (right_ne_zero_of_mul hz)⟩
    exact (hp.mem_or_mem hprod).elim (fun h => he (locus_eval P h hx))
      (fun h => hg' (locus_eval P h hy))

end
end Bogomolov
