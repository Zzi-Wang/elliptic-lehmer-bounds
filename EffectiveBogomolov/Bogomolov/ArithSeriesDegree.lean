import Bogomolov.ArithProductMinima
import Bogomolov.ArithStaircase

/-! A finite product inequality for the sum of arithmetic maxima of
projective linear series, with the cost of interpolation explicit. -/
namespace Bogomolov
open Finset
noncomputable section

theorem arithMean_add_const (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    arithMean (fun i => a i + x) n = arithMean a n + x := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [arithMean_mul,mul_add,arithMean_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_succ]

variable {X I J K F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype J] [Fintype K] {P : X → I → F} {Q : X → J → F} {R : X → K → F}
    {u : I → J → K}

def averageSlope (P : X → I → F) := seriesDegree P / (arithRank P:ℝ)

theorem averageSlope_nonneg (P : X → I → F) : 0 ≤ averageSlope P :=
  div_nonneg (seriesDegree_nonneg _) (Nat.cast_nonneg _)

theorem averageSlope_sum (P : X → I → F) (hp : 0 < arithRank P) :
    (arithRank P:ℝ) * averageSlope P = seriesDegree P :=
  mul_div_cancel₀ _ (by positivity)

theorem averageSlope_bound {C : ℝ} (hp : 0 < arithRank P)
    (h : ∀ s ∈ linearSeries P, s ≠ 0 → sectionSlope P s ≤ C) :
    averageSlope P ≤ C := by
  apply le_of_mul_le_mul_left _ (show 0 < (arithRank P:ℝ) by positivity)
  rw [averageSlope_sum P hp]
  exact seriesDegree_bound _ h

theorem SectionProduct.average (hu : SectionProduct P Q R u) (hd : SeriesDomain P Q)
    (hp : 0 < arithRank P) (hq : 0 < arithRank Q) :
    ((arithRank P:ℝ) + arithRank Q - 1) *
      (averageSlope P + averageSlope Q - Real.log (arithRank P * arithRank Q)) ≤
        arithRank R * averageSlope R := by
  have hr := hu.rank hd hp hq
  let L := Real.log (arithRank P * arithRank Q : ℝ)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have h := arith_staircase (seriesMaximum P) (seriesMaximum Q)
    (fun i => seriesMaximum R i + L) m n
    (fun i hi j hj => sub_le_iff_le_add.mp
      (hu.maximum hd (show i < arithRank P by omega) (show j < arithRank Q by omega)))
  have he : arithMean (seriesMaximum P) m = averageSlope P := by
    rw [averageSlope,seriesDegree,hm,Nat.cast_succ,arithMean]
  have he' : arithMean (seriesMaximum Q) n = averageSlope Q := by
    rw [averageSlope,seriesDegree,hn,Nat.cast_succ,arithMean]
  rw [he,he',arithMean_add_const] at h
  have h₁ : m+n+1 ≤ arithRank R := by omega
  have h₂ : (arithRank P:ℝ)+arithRank Q-1 = ((m+n:ℕ):ℝ)+1 := by
    rw [hm,hn]
    push_cast
    ring
  rw [h₂,averageSlope_sum _ (by omega)]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h) (by positivity))
  rw [arithMean_mul]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h₁)
    fun _ hi _ => seriesMaximum_nonneg _ (mem_range.mp hi)

end
end Bogomolov
