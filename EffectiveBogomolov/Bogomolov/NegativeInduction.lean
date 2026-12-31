import Bogomolov.NegativeCut

/-! Induction through successive function fields. The first difference
of negative-twist dimensions is bounded by the appropriate binomial
coefficient, uniformly in both degrees. -/
namespace Bogomolov
open Module Filter IntermediateField
noncomputable section
universe v

def NegativeStep {K L : Type*} [Field K] [Field L] [Algebra K L]
    (U V : Submodule K L) (r : ℕ) (b : ℤ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ m ≥ s, ∀ n : ℕ, negativeRank U V s m n ≤
    negativeRank U V s m (n+1) + b * binWindow r m n

def StepCase (L : Type v) [Field L] (r : ℕ) (b : ℤ) : Prop :=
  ∀ {K : Type v} [Field K] [Infinite K] [Algebra K L] {U V : Submodule K L},
    U.FG → V.FG → U ≠ ⊥ → V ≠ ⊥ →
    UpperPencil (biSpaceRank U V) (r+1) b → NegativeStep U V r b

variable {K : Type*} {L : Type v} [Field K] [Infinite K] [Field L] [Algebra K L]
    {U V : Submodule K L} {r : ℕ} {b : ℤ}
    (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥)
include hu hv hu' hv'

omit [Infinite K] in
theorem negativeRank_constant (h : UpperPencil (biSpaceRank U V) 0 b) :
    ∀ᶠ s : ℕ in atTop, ∀ m ≥ s, ∀ n : ℕ, negativeRank U V s m n ≤ b := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.order.top (i := 0) (j := 0) rfl)
  filter_upwards [eventually_ge_atTop (max k.1 k.2)] with s hs
  intro m hm n
  exact (negativeRank_le hu hv hu' hv' s m n).trans_eq
    ((hk (m,s) ⟨by change k.1 ≤ m;omega, by change k.2 ≤ s;omega⟩).trans h.degree)

theorem negativeRank_curve (h : UpperPencil (biSpaceRank U V) 1 b) :
    NegativeStep U V 0 b := by
  obtain ⟨t,ht,hc⟩ := negativeRank_restrict hu hv hu' hv' h
  let F := K⟮t⟯
  have hz := negativeRank_constant (restrictSeries_fg F hu) (restrictSeries_fg F hv)
    (restrictSeries_ne_bot F hu') (restrictSeries_ne_bot F hv') ht
  filter_upwards [hz,hc,h.linear_lt] with s hs hcut hlt
  intro m hm n
  rcases le_or_gt n m with hn | hn
  · refine (hcut m n).trans (add_le_add le_rfl ?_)
    simpa only [binWindow,ite_eq_left hn,Nat.choose_zero_right,Nat.cast_one,mul_one] using hs m hm n
  · rw [negativeRank_eq_zero hu hv (hlt m hm n hn),binWindow,ite_eq_right hn.not_ge,
      mul_zero,add_zero]
    exact negativeRank_nonneg ..

theorem negativeRank_induction (h : UpperPencil (biSpaceRank U V) (r+1+1) b)
    (ih : StepCase L r b) : NegativeStep U V (r+1) b := by
  obtain ⟨t,ht,hc⟩ := negativeRank_restrict hu hv hu' hv' h
  have : Infinite K⟮t⟯ := Infinite.of_injective (algebraMap K K⟮t⟯) (algebraMap K K⟮t⟯).injective
  have hm := ih (restrictSeries_fg _ hu) (restrictSeries_fg _ hv)
    (restrictSeries_ne_bot _ hu') (restrictSeries_ne_bot _ hv') ht
  have hz := negativeRank_vanish (restrictSeries_fg _ hu) (restrictSeries_fg _ hv) ht
  filter_upwards [hm,hz,hc] with s hs hv₀ hcut
  intro m hm' n
  exact (hcut m n).trans (add_le_add le_rfl (binWindow_upper (hv₀ m) (hs m hm') n))

omit hu hv hu' hv' in
theorem negativeRank_same (L : Type v) [Field L] (r : ℕ) (b : ℤ) :
    StepCase L r b := by
  induction r with
  | zero => exact fun hu hv hu' hv' h => negativeRank_curve hu hv hu' hv' h
  | succ r ih => exact fun hu hv hu' hv' h => negativeRank_induction hu hv hu' hv' h ih

theorem negativeRank_step (h : UpperPencil (biSpaceRank U V) (r+1) b) :
    NegativeStep U V r b := by
  cases r with
  | zero => exact negativeRank_curve hu hv hu' hv' h
  | succ r => exact negativeRank_induction hu hv hu' hv' h (negativeRank_same L r b)

theorem negativeRank_sharp (h : UpperPencil (biSpaceRank U V) (r+1) b) :
    ∀ᶠ s : ℕ in atTop, ∀ m n : ℕ,
      biSpaceRank U V (m,s) - b * binWindow (r+1) (m+s) 0 +
        b * binWindow (r+1) (m+s) n ≤ negativeRank U V s (m+s) n := by
  filter_upwards [negativeRank_step hu hv hu' hv' h] with s hs
  intro m n
  exact le_trans (add_le_add (sub_le_sub (negativeRank_lower hu hv hu' hv' s m) le_rfl) le_rfl)
    (binWindow_lower (hs (m+s) (Nat.le_add_left _ _)) n)

end
end Bogomolov

