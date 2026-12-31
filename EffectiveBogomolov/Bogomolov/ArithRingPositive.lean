import Bogomolov.ArithGridOrder

/-! Every mixed forward difference of a bihomogeneous Hilbert function
is eventually nonnegative. The proof splits by the colon ideal and
does not require a general-position hypothesis on the field. -/
namespace Bogomolov
open Filter Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def GridPositive (H : Grid → ℤ) : Prop :=
  ∀ i j, ∀ᶠ k in atTop, 0 ≤ mixedDiff H i j k

variable {H G : Grid → ℤ}

theorem mixedDiff_add (H G : Grid → ℤ) (i j : ℕ) :
    mixedDiff (H+G) i j = mixedDiff H i j + mixedDiff G i j := by
  unfold mixedDiff gridDiff
  rw [fwdDiff_iter_add,fwdDiff_iter_add]

theorem mixedDiff_shift (H : Grid → ℤ) (i j : ℕ) (d k : Grid) :
    mixedDiff (fun u => H (u+d)) i j k = mixedDiff H i j (k+d) := by
  unfold mixedDiff gridDiff
  have he : (fwdDiff gridY)^[j] (fun u => H (u+d)) =
      (fun u => (fwdDiff gridY)^[j] H (u+d)) :=
    funext fun _ => fwdDiff_iter_comp_add _ _ _ _ _
  rw [he,fwdDiff_iter_comp_add]

theorem grid_shift_eventually (d : Grid) {p : Grid → Prop} :
    (∀ᶠ k in atTop, p (k+d)) ↔ ∀ᶠ k in atTop, p k := by
  refine ⟨?_,fun he => (grid_shift d).eventually he⟩
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+d)] with k hk
  have hn : N ≤ k-d := ⟨Nat.le_sub_of_add_le hk.1,Nat.le_sub_of_add_le hk.2⟩
  have hd : d ≤ k := le_trans (show d ≤ N+d from
    ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩) hk
  have e : k-d+d = k := Prod.ext (Nat.sub_add_cancel hd.1) (Nat.sub_add_cancel hd.2)
  simpa only [e] using hN _ hn

theorem GridPositive.shift (h : GridPositive H) (d : Grid) :
    GridPositive (fun k => H (k+d)) := by
  intro i j
  simp_rw [mixedDiff_shift]
  exact (grid_shift d).eventually (h i j)

theorem GridPositive.add (h : GridPositive H) (g : GridPositive G) : GridPositive (H+G) := by
  intro i j
  rw [mixedDiff_add]
  filter_upwards [h i j,g i j] with k hk hk'
  exact add_nonneg hk hk'

theorem gridPositive_zero : GridPositive (fun _ => 0) := by
  intro i j
  rw [mixedDiff,gridDiff_zero,gridDiff_zero]
  exact Eventually.of_forall fun _ => le_rfl

variable {I J F : Type*} [Field F] {U : Ideal (MvPolynomial (I ⊕ J) F)}
    [Finite I] [Finite J]

theorem biHilbert_nonneg (U : Ideal (MvPolynomial (I ⊕ J) F)) (k : Grid) :
    0 ≤ biHilbert U k := by
  have := biPiece_finite I J F k
  apply sub_nonneg.mpr
  exact Int.ofNat_le.mpr (Submodule.finrank_mono (show biKernel U k ≤ biPiece I J F k
    from inf_le_left))

theorem biHilbert_positive (hu : BiHomogeneous U) : GridPositive (biHilbert U) := by
  have wf : WellFounded (fun U V : Ideal (MvPolynomial (I ⊕ J) F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    intro i j
    by_cases hz : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := hz
      exact Eventually.of_forall (biHilbert_nonneg U)
    obtain ⟨d,hd,a,b,he⟩ : ∃ d : Grid, (d = (1,0) ∨ d = (0,1)) ∧
        ∃ a b : ℕ, ∀ H, mixedDiff H i j = mixedDiff (fwdDiff d H) a b := by
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hz ⟨rfl,rfl⟩)
        | succ j => exact ⟨gridY,Or.inr rfl,0,j,fun H => (mixedDiff_right H 0 j).symm⟩
      | succ i => exact ⟨gridX,Or.inl rfl,i,j,fun H => (mixedDiff_left H i j).symm⟩
    by_cases hx : ∀ l, biWeight I J l = d → X l ∈ U
    · apply (grid_shift_eventually d).mp
      simp_rw [← mixedDiff_shift]
      rw [show (fun k => biHilbert U (k+d)) = (fun _ => 0) from
        funext (biHilbert_empty (biPiece_missing hd hx))]
      exact gridPositive_zero i j
    push Not at hx
    obtain ⟨l,hl,hx⟩ := hx
    let f : MvPolynomial (I ⊕ J) F := X l
    have hf : f ∈ biPiece I J F d := by
      rw [← hl]
      exact isWeightedHomogeneous_X _ _ _
    have hv : U < U ⊔ Ideal.span {f} :=
      lt_of_le_not_ge le_sup_left fun hg => hx (hg ((le_sup_right :
        Ideal.span {f} ≤ U ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _))))
    have hf' : BiHomogeneous (Ideal.span {f}) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
    have hq := (ih _ hv (hu.sup hf')).shift d
    have hc : U ≤ U.colon {f} :=
      fun _ ha => Submodule.mem_colon_singleton.mpr (U.mul_mem_right f ha)
    have eq := bi_hilbert_cut hu hf (X_ne_zero l)
    rcases hc.eq_or_lt with ec | lt
    · have hdiff : fwdDiff d (biHilbert U) = fun k => biHilbert (U ⊔ Ideal.span {f}) (k+d) := by
        funext k
        rw [fwdDiff,eq k,← ec,add_sub_cancel_left]
      rw [he,hdiff]
      exact hq a b
    · apply (grid_shift_eventually d).mp
      simp_rw [← mixedDiff_shift]
      rw [show (fun k => biHilbert U (k+d)) =
        biHilbert (U.colon {f}) + (fun k => biHilbert (U ⊔ Ideal.span {f}) (k+d))
        from funext eq]
      exact ((ih _ lt (bi_colon hu hf)).add hq) i j

end
end Bogomolov
