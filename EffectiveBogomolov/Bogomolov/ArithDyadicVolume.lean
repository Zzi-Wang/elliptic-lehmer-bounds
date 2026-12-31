import Bogomolov.ArithLatticeCount
import Bogomolov.ArithMinima

/-! Converting the dyadic lattice count into a sum of section slopes. -/
namespace Bogomolov
open Filter Finset Module Real
noncomputable section

theorem dyadic_time_count (n : ℕ) (x B : ℝ) (hx : 0 ≤ x) (hB : 0 ≤ B) :
    (∑ k ∈ range n, if k * log 2 - B ≤ x then log 2 else 0) ≤ x+B+log 2 := by
  let S := (range n).filter (fun k : ℕ => k * log 2 - B ≤ x)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  change (S.card:ℝ)*log 2 ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  · let k := S.max' h
    have hk : k * log 2 - B ≤ x := (mem_filter.mp (S.max'_mem h)).2
    have hs : S ⊆ range (k+1) := fun _ hi =>
      mem_range.mpr (Nat.lt_succ_of_le (S.le_max' _ hi))
    have hs' : S.card ≤ k+1 := (card_le_card hs).trans (card_range _).le
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs') h₂
    rw [Nat.cast_succ] at ht
    linarith

variable {X I F : Type*} [Field F] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (P : X → I → F)

theorem dyadic_series_level (B : ℝ) (k : ℕ) :
    finrank F (smallSeries P (k * log 2 - B)) * log 2 ≤
      ∑ i ∈ range (arithRank P), if k * log 2 - B ≤ seriesMaximum P i then log 2 else 0 := by
  let t := k * log 2 - B
  let r := finrank F (smallSeries P t)
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hr : r ≤ arithRank P := smallSeries_rank_le _ _
  calc
    _ = ∑ _i ∈ range r, log 2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ = ∑ i ∈ range r, if k*log 2-B ≤ seriesMaximum P i then log 2 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have h : t ≤ seriesMaximum P i :=
        le_csSup (seriesThresholds_bdd _ _) (show t ∈ seriesThresholds P i from mem_range.mp hi)
      exact (ite_eq_left h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => by split <;> positivity

theorem dyadic_series_estimate {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ((∑ k ∈ range n, finrank F (smallSeries P (k*log 2-B)) : ℕ):ℝ) * log 2 ≤
      seriesDegree P + arithRank P * (B+log 2) := by
  rw [Nat.cast_sum,sum_mul]
  apply (sum_le_sum (s := range n) fun k _ => dyadic_series_level P B k).trans
  rw [sum_comm]
  have h := sum_le_sum (s := range (arithRank P)) fun i hi =>
    dyadic_time_count n _ B (seriesMaximum_nonneg P (mem_range.mp hi)) hB
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at h
  rw [seriesDegree,mul_add,← add_assoc]
  exact h

theorem dyadic_degree_lower {M J : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [Fintype J] [DecidableEq J]
    (v : J → M) (c : J → M →ₗ[ℤ] ℚ) (b : Basis J ℤ M)
    (hi : LinearIndependent ℤ v) (hb : b.det v ≠ 0)
    (hc : ∀ i j, c i (v j) = if i = j then 1 else 0)
    {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ k : ℕ, finrank ℤ (latticeLevel c k) ≤
      D * finrank F (smallSeries P (k*log 2-B))) :
    log ((b.det v).natAbs:ℝ) ≤ D * (seriesDegree P + arithRank P * (B+log 2)) := by
  obtain ⟨n,hn⟩ := lattice_count v c b hi hb hc
  have ht := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (sum_le_sum (s := range n) fun k _ => hr k))
  rw [← mul_sum] at ht
  have h := log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hb)) (Nat.cast_le.mpr ht)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dyadic_series_estimate P hB n) (Nat.cast_nonneg _))

end
end Bogomolov
