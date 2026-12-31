import Bogomolov.ArithSectionProduct
import Bogomolov.ArithHopf

/-! Filtration of projective linear series by arithmetic section slopes.
Indices of successive maxima start at zero. -/
namespace Bogomolov
open Module Set Finset
noncomputable section
variable {X I J K F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype J] [Fintype K] (P : X → I → F)

def smallSeries (a : ℝ) :=
  Submodule.span F {s | s ∈ linearSeries P ∧ s ≠ 0 ∧ a ≤ sectionSlope P s}

theorem smallSeries_le (a : ℝ) : smallSeries P a ≤ linearSeries P :=
  Submodule.span_le.mpr fun _ h => h.1

theorem smallSeries_monotone {a b : ℝ} (h : a ≤ b) : smallSeries P b ≤ smallSeries P a :=
  Submodule.span_mono fun _ hs => ⟨hs.1,hs.2.1,h.trans hs.2.2⟩

theorem smallSeries_finite (a : ℝ) : Module.Finite F (smallSeries P a) := by
  have := linearSeries_finite P
  exact Submodule.finiteDimensional_of_le (smallSeries_le P a)

theorem smallSeries_eq {a : ℝ} (ha : a ≤ 0) : smallSeries P a = linearSeries P := by
  apply le_antisymm (smallSeries_le _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change (fun x => P x i) ∈ smallSeries P a
  by_cases hi : (fun x => P x i) = 0
  · rw [hi];exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨coordinate_section P i,hi,ha.trans (sectionSlope_coordinate _ _)⟩

theorem smallSeries_rank_le (a : ℝ) : finrank F (smallSeries P a) ≤ arithRank P := by
  have := linearSeries_finite P
  rw [← linearSeries_rank]
  exact Submodule.finrank_mono (smallSeries_le _ _)

theorem smallSeries_witness {a : ℝ} (h : 0 < finrank F (smallSeries P a)) :
    ∃ s ∈ linearSeries P, s ≠ 0 ∧ a ≤ sectionSlope P s := by
  by_contra! he
  have hz : smallSeries P a = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    exact fun s hs => False.elim ((he s hs.1 hs.2.1).not_ge hs.2.2)
  rw [hz] at h
  simp at h

def seriesThresholds (k : ℕ) := {a : ℝ | k < finrank F (smallSeries P a)}

def seriesMaximum (k : ℕ) := sSup (seriesThresholds P k)

def seriesDegree := ∑ k ∈ Finset.range (arithRank P), seriesMaximum P k

theorem seriesThresholds_nonempty {k : ℕ} (hk : k < arithRank P) :
    (seriesThresholds P k).Nonempty :=
  ⟨0,by change k < finrank F (smallSeries P 0);rw [smallSeries_eq _ le_rfl,linearSeries_rank];exact hk⟩

theorem seriesThresholds_bdd (k : ℕ) : BddAbove (seriesThresholds P k) := by
  refine ⟨grassHeight (Submodule.span F (Set.range P)),fun a ha => ?_⟩
  obtain ⟨s,_,_,hs⟩ := smallSeries_witness P ((Nat.zero_le k).trans_lt ha)
  exact hs.trans (sectionSlope_zero_bound P _)

theorem seriesMaximum_nonneg {k : ℕ} (hk : k < arithRank P) : 0 ≤ seriesMaximum P k := by
  apply le_csSup (seriesThresholds_bdd _ _)
  change k < finrank F (smallSeries P 0)
  rw [smallSeries_eq _ le_rfl,linearSeries_rank]
  exact hk

theorem seriesMaximum_bound {k : ℕ} (hk : k < arithRank P)
    {C : ℝ} (h : ∀ s ∈ linearSeries P, s ≠ 0 → sectionSlope P s ≤ C) :
    seriesMaximum P k ≤ C := by
  apply csSup_le (seriesThresholds_nonempty P hk)
  intro a ha
  obtain ⟨s,hs,hn,hle⟩ := smallSeries_witness P ((Nat.zero_le k).trans_lt ha)
  exact hle.trans (h s hs hn)

theorem seriesMaximum_lt_rank {k : ℕ} {a : ℝ} (ha : a < seriesMaximum P k)
    (hk : k < arithRank P) : k < finrank F (smallSeries P a) := by
  have := smallSeries_finite P a
  obtain ⟨b,hb,h⟩ := exists_lt_of_lt_csSup (seriesThresholds_nonempty P hk) ha
  exact lt_of_lt_of_le hb (Submodule.finrank_mono (smallSeries_monotone P h.le))

theorem seriesDegree_nonneg : 0 ≤ seriesDegree P :=
  sum_nonneg fun _ h => seriesMaximum_nonneg P (mem_range.mp h)

theorem seriesDegree_bound {C : ℝ}
    (h : ∀ s ∈ linearSeries P, s ≠ 0 → sectionSlope P s ≤ C) :
    seriesDegree P ≤ arithRank P * C := by
  rw [← nsmul_eq_mul,← card_range (arithRank P),← sum_const]
  exact sum_le_sum fun _ hk => seriesMaximum_bound _ (mem_range.mp hk) h

end
end Bogomolov
