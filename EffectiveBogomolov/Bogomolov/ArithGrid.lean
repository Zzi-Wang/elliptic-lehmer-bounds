import Bogomolov.ArithWeightedCut
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Numerical polynomiality in each variable, uniformly in the other
variable, for the bihomogeneous Hilbert function. -/
namespace Bogomolov
open Filter Function Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

abbrev Grid := ℕ × ℕ

def gridDiff (d : Grid) (n : ℕ) := (fwdDiff d : (Grid → ℤ) → Grid → ℤ)^[n]

def gridDies (d : Grid) (n : ℕ) (H : Grid → ℤ) :=
  ∀ᶠ k in atTop, gridDiff d n H k = 0

def gridNumerical (d : Grid) (H : Grid → ℤ) := ∃ n, gridDies d n H

variable {d : Grid} {H G : Grid → ℤ} {m n : ℕ}

theorem grid_shift (d : Grid) : Tendsto (fun k : Grid => k+d) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ k+d from ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩) tendsto_id

theorem gridDiff_succ (d : Grid) (n : ℕ) (H : Grid → ℤ) (k : Grid) :
    gridDiff d (n+1) H k = gridDiff d n H (k+d) - gridDiff d n H k := by
  rw [gridDiff,iterate_succ_apply']
  rfl

theorem gridDies.mono (h : gridDies d n H) (hm : n ≤ m) : gridDies d m H := by
  induction m,hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    filter_upwards [ih,(grid_shift d).eventually ih] with k hk hk'
    rw [gridDiff_succ,hk,hk',sub_self]

theorem gridNumerical.add (h : gridNumerical d H) (h' : gridNumerical d G) :
    gridNumerical d (H+G) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨max n m,?_⟩
  filter_upwards [hn.mono (le_max_left n m),hm.mono (le_max_right n m)] with k hk hk'
  unfold gridDiff at *
  rw [fwdDiff_iter_add,Pi.add_apply,hk,hk',add_zero]

theorem gridNumerical_shift (d e : Grid) (H : Grid → ℤ) :
    gridNumerical d (fun k => H (k+e)) ↔ gridNumerical d H := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨M,hM⟩ := eventually_atTop.mp hn
    refine ⟨n,eventually_atTop.mpr ⟨M+e,fun k hk => ?_⟩⟩
    have h : M ≤ k-e := by
      obtain ⟨h₁,h₂⟩ := hk
      simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
      exact ⟨Nat.le_sub_of_add_le h₁,Nat.le_sub_of_add_le h₂⟩
    have h' := hM _ h
    have he : e ≤ k := le_trans (show e ≤ M+e from
      ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩) hk
    have he' : k-e+e = k := Prod.ext (Nat.sub_add_cancel he.1) (Nat.sub_add_cancel he.2)
    rw [gridDiff,fwdDiff_iter_comp_add,he'] at h'
    exact h'
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    filter_upwards [(grid_shift e).eventually hn] with k hk
    rw [gridDiff,fwdDiff_iter_comp_add]
    exact hk

theorem gridNumerical_diff (h : gridNumerical d (fwdDiff d H)) : gridNumerical d H := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  unfold gridDies gridDiff
  rw [iterate_succ_apply]
  exact hn

variable {I J F : Type*} [Field F] {U : Ideal (MvPolynomial (I ⊕ J) F)}

theorem biPiece_missing (hd : d = (1,0) ∨ d = (0,1))
    (h : ∀ i, biWeight I J i = d → X i ∈ U) :
    biPiece I J F d ≤ U.restrictScalars F := by
  rw [biPiece_eq,biStage]
  rcases hd with rfl | rfl
  · simp only [pow_one,pow_zero,mul_one]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h (.inl i) rfl
  · simp only [pow_one,pow_zero,one_mul]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h (.inr j) rfl

theorem biHilbert_empty (h : biPiece I J F d ≤ U.restrictScalars F) (k : Grid) :
    biHilbert U (k+d) = 0 := by
  have hl : biPiece I J F (k+d) ≤ U.restrictScalars F := by
    rw [biPiece_eq,biStage_add,← biPiece_eq I J F d]
    exact Submodule.mul_le.mpr fun a _ _ hb => U.mul_mem_left a (h hb)
  rw [biHilbert,biKernel,inf_eq_left.mpr hl,sub_self]


variable [Finite I] [Finite J]

theorem biHilbert_numerical (hu : BiHomogeneous U) (hd : d = (1,0) ∨ d = (0,1)) :
    gridNumerical d (biHilbert U) := by
  have wf : WellFounded (fun U V : Ideal (MvPolynomial (I ⊕ J) F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    by_cases hx : ∀ i, biWeight I J i = d → X i ∈ U
    · apply (gridNumerical_shift d d _).mp
      exact ⟨0,Eventually.of_forall (biHilbert_empty (biPiece_missing hd hx))⟩
    push Not at hx
    obtain ⟨i,hi,hx⟩ := hx
    let f : MvPolynomial (I ⊕ J) F := X i
    have hf : f ∈ biPiece I J F d := by
      rw [← hi]
      exact isWeightedHomogeneous_X _ _ _
    have hv : U < U ⊔ Ideal.span {f} :=
      lt_of_le_not_ge le_sup_left fun he => hx (he ((le_sup_right :
        Ideal.span {f} ≤ U ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _))))
    have hf' : BiHomogeneous (Ideal.span {f}) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
    have hq := (gridNumerical_shift d d _).mpr (ih _ hv (hu.sup hf'))
    have hc : U ≤ U.colon {f} :=
      fun _ ha => Submodule.mem_colon_singleton.mpr (U.mul_mem_right f ha)
    have he := bi_hilbert_cut hu hf (X_ne_zero i)
    rcases hc.eq_or_lt with eq | lt
    · apply gridNumerical_diff
      have heq : fwdDiff d (biHilbert U) = fun j => biHilbert (U ⊔ Ideal.span {f}) (j+d) := by
        funext j
        rw [fwdDiff,he j,← eq,add_sub_cancel_left]
      rwa [heq]
    · apply (gridNumerical_shift d d _).mp
      rw [show (fun j => biHilbert U (j+d)) =
        (biHilbert (U.colon {f})) + (fun j => biHilbert (U ⊔ Ideal.span {f}) (j+d))
        from funext he]
      exact (ih _ lt (bi_colon hu hf)).add hq

end
end Bogomolov
