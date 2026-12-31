import Bogomolov.HilbertExact
import Bogomolov.Differences

/-! Polynomiality of all projective Hilbert functions by Noetherian induction.
No Krull dimension, degree or Hilbert polynomial is supplied by the caller. -/
open MvPolynomial Filter
namespace Bogomolov
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I F : Type*} [Field F] {U : Ideal (MvPolynomial I F)}

private theorem hilbert_irrelevant (hx : ∀ i, X i ∈ U) (n : ℕ) :
    hilbert U (n+1) = 0 := by
  have one : homogeneousSubmodule I F 1 ≤ U.restrictScalars F := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hx i
  have le : homogeneousSubmodule I F (n+1) ≤ U.restrictScalars F := by
    rw [← homogeneousSubmodule_one_pow, pow_succ]
    exact Submodule.mul_le.mpr fun a _ _ hb => U.mul_mem_left a (one hb)
  unfold hilbert piece
  rw [inf_eq_left.mpr le, sub_self]

variable [Finite I]

theorem hilbert_numerical (hU : U.IsHomogeneous (homogeneousSubmodule I F)) :
    Numerical (hilbert U) := by
  have wf : WellFounded (fun U V : Ideal (MvPolynomial I F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    by_cases hx : ∀ i, X i ∈ U
    · apply (numerical_shift _ 1).mp
      exact ⟨0,Eventually.of_forall (hilbert_irrelevant hx)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hx
    let f : MvPolynomial I F := X i
    have hf : f.IsHomogeneous 1 := isHomogeneous_X F i
    have hv : U < U ⊔ Ideal.span {f} := by
      refine lt_of_le_not_ge le_sup_left (fun he => hi ?_)
      exact he ((le_sup_right : Ideal.span {f} ≤ U ⊔ Ideal.span {f})
        (Ideal.subset_span (Set.mem_singleton f)))
    have hp : (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule I F) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1,hf⟩)
    have hq := (numerical_shift _ 1).mpr (ih _ hv (hU.sup hp))
    have hc : U ≤ U.colon {f} :=
      fun _ ha => Submodule.mem_colon_singleton.mpr (U.mul_mem_right f ha)
    have eq := hilbert_cut hU hf (X_ne_zero i)
    rcases hc.eq_or_lt with he | lt
    · apply numerical_of_difference
      have hh : (fun n => hilbert U (n+1) - hilbert U n) =
          (fun n => hilbert (U ⊔ Ideal.span {f}) (n+1)) := by
        funext n
        rw [eq n, ← he, add_sub_cancel_left]
      rwa [hh]
    · apply (numerical_shift _ 1).mp
      rw [show (fun n => hilbert U (n+1)) =
        (fun n => hilbert (U.colon {f}) n + hilbert (U ⊔ Ideal.span {f}) (n+1))
        from funext eq]
      exact (ih _ lt (homogeneous_colon hU hf)).add hq

/-- A nonzero homogeneous equation on an integral projective variety lowers
the dimension of every nonempty closed subvariety on which it vanishes. -/
theorem hilbert_dim_lt {V : Ideal (MvPolynomial I F)}
    (hU : U.IsHomogeneous (homogeneousSubmodule I F))
    (hV : V.IsHomogeneous (homogeneousSubmodule I F)) (hUV : U ≤ V)
    (hpos : ∀ n, 0 < hilbert V n) {d : ℕ} {f : MvPolynomial I F}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) (hmem : f ∈ V) (hreg : U.colon {f} = U) :
    dimOf (hilbert V) < dimOf (hilbert U) := by
  apply (hilbert_numerical hV).dim_cut (hilbert_numerical hU) hpos d
  intro n
  have hle : U ⊔ Ideal.span {f} ≤ V := sup_le hUV (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  rw [hilbert_cut hU hf hne, hreg]
  exact add_le_add_right (hilbert_antitone hle (n+d)) _
end
end Bogomolov
