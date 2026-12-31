import Bogomolov.PrimeLocus

/-! Lower bounds for chains of irreducible closed subsets from Hilbert
differences, including cuts whose ideal need not be reduced. -/
namespace Bogomolov
open MvPolynomial Set Filter
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dies_shift {f : ℕ → ℤ} (k d : ℕ) :
    Dies (fun n => f (n+d)) k ↔ Dies f k := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N+d,fun n hn => ?_⟩
    have he := hN (n-d) (by omega)
    rwa [diff_shift,Nat.sub_add_cancel (by omega)] at he
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    rw [diff_shift]
    exact hN _ (by omega)

theorem Dies.add {f g : ℕ → ℤ} {k : ℕ} (hf : Dies f k) (hg : Dies g k) :
    Dies (fun n => f n + g n) k := by
  unfold Dies
  filter_upwards [hf,hg] with n hn hm
  change diff k (f+g) n = 0
  unfold diff at *
  rw [fwdDiff_iter_add,Pi.add_apply,hn,hm,zero_add]

variable {I A F : Type*} [Field F] {P : A → I → F} {S : Set A}
    {U : Ideal (MvPolynomial I F)}

private theorem irrelevant_dies (hu : ∀ i, X i ∈ U) (k : ℕ) : Dies (hilbert U) k := by
  apply Dies.mono (k := 0) _ (Nat.zero_le k)
  apply (dies_shift 0 1).mp
  refine Eventually.of_forall fun n => ?_
  have hone : homogeneousSubmodule I F 1 ≤ U.restrictScalars F := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hu i
  have le : homogeneousSubmodule I F (n+1) ≤ U.restrictScalars F := by
    rw [← homogeneousSubmodule_one_pow,pow_succ]
    exact Submodule.mul_le.mpr fun a _ _ hb => U.mul_mem_left a (hone hb)
  change hilbert U (n+1) = 0
  rw [hilbert,piece,inf_eq_left.mpr le,sub_self]

variable [Finite I]

theorem homogeneous_prime_above (hU : U.IsHomogeneous (homogeneousSubmodule I F))
    (k : ℕ) (hh : ¬ Dies (hilbert U) k) :
    ∃ V : Ideal (MvPolynomial I F), U ≤ V ∧ V.IsHomogeneous (homogeneousSubmodule I F) ∧
      V.IsPrime ∧ ¬ Dies (hilbert V) k := by
  classical
  have wf : WellFounded (fun U V : Ideal (MvPolynomial I F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    by_cases hp : U.IsPrime
    · exact ⟨U,le_rfl,hU,hp,hh⟩
    have hne : U ≠ ⊤ := by
      intro h
      exact hh (irrelevant_dies (fun _ => by rw [h]; trivial) _)
    rw [hU.isPrime_iff] at hp
    have hnot := mt (fun h => And.intro hne h) hp
    push Not at hnot
    obtain ⟨a,b,⟨d,hd⟩,_,hab,ha,hb⟩ := hnot
    have hf : a.IsHomogeneous d := hd
    have h₁ : U < U.colon {a} := by
      refine lt_of_le_not_ge (fun _ h => Submodule.mem_colon_singleton.mpr
        (U.mul_mem_right a h)) fun h => hb (h ?_)
      exact Submodule.mem_colon_singleton.mpr (show b*a ∈ U by rw [mul_comm];exact hab)
    have h₂ : U < U ⊔ Ideal.span {a} :=
      lt_of_le_not_ge le_sup_left fun h => ha (h ((le_sup_right : Ideal.span {a} ≤ U ⊔ Ideal.span {a}) (Ideal.subset_span rfl)))
    have hA : (Ideal.span {a}).IsHomogeneous (homogeneousSubmodule I F) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d,hf⟩)
    by_cases h₃ : Dies (hilbert (U.colon {a})) k
    · have h₄ : ¬Dies (hilbert (U ⊔ Ideal.span {a})) k := by
        intro h₄
        apply hh
        apply (dies_shift k d).mp
        have hn : a ≠ 0 := fun he => ha (he.symm ▸ U.zero_mem)
        rw [show (fun n => hilbert U (n+d)) =
            fun n => hilbert (U.colon {a}) n + hilbert (U ⊔ Ideal.span {a}) (n+d)
          from funext (hilbert_cut hU hf hn)]
        exact h₃.add ((dies_shift k d).mpr h₄)
      obtain ⟨V,hv,hV,hp',hV'⟩ := ih _ h₂ (hU.sup hA) h₄
      exact ⟨V,h₂.le.trans hv,hV,hp',hV'⟩
    · obtain ⟨V,hv,hV,hp',hV'⟩ := ih _ h₁ (homogeneous_colon hU hf) h₃
      exact ⟨V,h₁.le.trans hv,hV,hp',hV'⟩

variable [IsAlgClosed F]

theorem hyperplane_step (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsIrreducible _ (zariski P) S) (hS : @IsClosed _ (zariski P) S)
    {k : ℕ} (hk : k < dimension P S) :
    ∃ Z : Set A, Z ⊂ S ∧ @IsClosed _ (zariski P) Z ∧
      @IsIrreducible _ (zariski P) Z ∧ k ≤ dimension P Z := by
  classical
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
  let U := locusIdeal P S
  let W := U ⊔ Ideal.span {X i}
  have hu := locus_homogeneous P S
  have he : U.colon {X i} = U := locus_colon P hs (isHomogeneous_X F i) hx
    (by rw [eval_X]; exact hi)
  have hw : W.IsHomogeneous (homogeneousSubmodule I F) :=
    hu.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1,isHomogeneous_X F i⟩))
  have hh : ¬ Dies (hilbert W) k := by
    intro h
    apply hk.not_ge
    apply Nat.sInf_le (s := {n : ℕ | Dies (hilbert U) (n+1)})
    change Dies (hilbert U) (k+1)
    have eq : (fun n => hilbert W (n+1)) = fwdDiff 1 (hilbert U) := by
      funext n
      have hc' := hilbert_cut (U := U) hu (isHomogeneous_X F i) (X_ne_zero i) n
      rw [he] at hc'
      change hilbert W (n+1) = hilbert U (n+1) - hilbert U n
      exact eq_sub_of_add_eq' hc'.symm
    have h' := (dies_shift k 1).mpr h
    rw [eq] at h'
    unfold Dies diff
    rw [Function.iterate_succ_apply]
    exact h'
  obtain ⟨V,hV,hvh,hvp,hvn⟩ := homogeneous_prime_above hw k hh
  have ha : locusIdeal P univ ≤ V := (locus_antitone P (subset_univ S)).trans
    ((le_sup_left : U ≤ W).trans hV)
  have hvx : ¬ ∀ j, X j ∈ V := fun h => hvn (irrelevant_dies h _)
  obtain ⟨j,hj⟩ := not_forall.mp hvx
  have hv := prime_locus P V hc hvh hvp ha hj
  refine ⟨vanishingSet P V,⟨?_,?_⟩,vanishingSet_closed P V hvh,
    irreducible_of_locus_prime P (by rwa [hv]),?_⟩
  · intro y hy
    have hz : y ∈ vanishingSet P U :=
      fun f hf => hy f (hV ((le_sup_left : U ≤ W) hf))
    rwa [show vanishingSet P U = S from vanishingSet_locus P hS] at hz
  · intro h
    have hz := h hx (X i) (hV ((le_sup_right : Ideal.span {X i} ≤ W) (Ideal.subset_span rfl)))
    rw [eval_X] at hz
    exact hi hz
  · rw [dimension,hv]
    exact le_of_not_gt fun h => hvn ((hilbert_numerical hvh).dies.mono h)

end
end Bogomolov
