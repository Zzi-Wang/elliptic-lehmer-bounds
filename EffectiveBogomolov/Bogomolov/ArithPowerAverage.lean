import Bogomolov.ArithPowerSmallProduct

/-! The sparse subsequence of the successive maxima controls the
entire weighted staircase up to the largest single slope. -/
namespace Bogomolov
open Finset Filter Module Real
noncomputable section

theorem arith_sum_blocks (f : ℕ → ℝ) (hf : Antitone f) (k m : ℕ) :
    (m:ℝ) * (∑ i ∈ range (k+1), f (m*i)) ≤
      (m:ℝ)*f 0 + ∑ i ∈ range (m*k), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,Nat.mul_succ,sum_range_add f,← add_assoc]
    apply add_le_add ih
    rw [show (m:ℝ)*f (m*k+m) = ∑ _j ∈ range m, f (m*k+m) by
      rw [sum_const,card_range,nsmul_eq_mul]]
    exact sum_le_sum fun j hj => hf (Nat.add_le_add_left (mem_range.mp hj).le _)

def arithExtend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

theorem arithExtend_mean {n : ℕ} (x : Fin (n+1) → ℝ) :
    arithMean (arithExtend x) n = (∑ i, x i) / ((n+1:ℕ):ℝ) := by
  rw [arithMean,Nat.cast_succ,← Fin.sum_univ_eq_sum_range]
  simp only [arithExtend,Fin.isLt,↓reduceDIte,Fin.eta]

theorem arith_fin_staircase {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {α : Fin p → ℝ} {β : Fin q → ℝ} {C : ℝ} {f : ℕ → ℝ}
    (h : ∀ i j, α i + β j - C ≤ f (i.val+j.val)) :
    ((p:ℝ)+q-1)*((∑ i, α i)/p + (∑ j, β j)/q - C) ≤
      ∑ l ∈ range (p+q-2+1), f l := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have ht := arith_staircase (arithExtend α) (arithExtend β) (fun i => f i+C) p q
    (fun i hi j hj => by
      simp only [arithExtend,dite_eq_left (Nat.lt_succ_of_le hi),dite_eq_left (Nat.lt_succ_of_le hj)]
      exact sub_le_iff_le_add.mp (h ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩))
  rw [arithExtend_mean,arithExtend_mean,arithMean_add_const] at ht
  rw [show (p.succ:ℝ)+q.succ-1 = ((p+q:ℕ):ℝ)+1 by push_cast;ring,
    show p.succ+q.succ-2 = p+q by omega,← arithMean_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ht) (by positivity)

variable {X I F : Type*} [Field F] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (P : X → I → F)

theorem seriesMaximum_past {i : ℕ} (hi : arithRank P ≤ i) : seriesMaximum P i = 0 := by
  have he : seriesThresholds P i = ∅ := Set.eq_empty_of_forall_notMem
    (fun t ht => (lt_of_lt_of_le ht (smallSeries_rank_le P t)).not_ge hi)
  rw [seriesMaximum,he,Real.sSup_empty]

theorem seriesMaximum_antitone : Antitone (seriesMaximum P) := by
  intro i j hij
  by_cases hj : j < arithRank P
  · exact csSup_le_csSup (seriesThresholds_bdd _ _) (seriesThresholds_nonempty _ hj)
      (fun _ ht => hij.trans_lt ht)
  rw [seriesMaximum_past _ (le_of_not_gt hj)]
  rcases lt_or_ge i (arithRank P) with hi|hi
  · exact seriesMaximum_nonneg _ hi
  · rw [seriesMaximum_past _ hi]

theorem seriesMaximum_sum_le (k : ℕ) : ∑ i ∈ range k, seriesMaximum P i ≤ seriesDegree P := by
  unfold seriesDegree
  rcases le_total k (arithRank P) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ hi _ => seriesMaximum_nonneg P (mem_range.mp hi))
  · exact (Finset.sum_subset (range_mono h)
      (fun i _ hi => seriesMaximum_past P (le_of_not_gt (fun h => hi (mem_range.mpr h))))).symm.le

theorem seriesMaximum_sparse (k m : ℕ) :
    (m:ℝ) * (∑ i ∈ range (k+1), seriesMaximum P (m*i)) ≤
      (m:ℝ)*seriesMaximum P 0 + seriesDegree P :=
  (arith_sum_blocks _ (seriesMaximum_antitone P) k m).trans
    (add_le_add le_rfl (seriesMaximum_sum_le P _))

end
end Bogomolov
