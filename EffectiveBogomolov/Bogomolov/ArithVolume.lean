import Bogomolov.ArithReplicationLimit
import Bogomolov.ArithSlopesReplication
import Bogomolov.ArithHilbertLimit

/-! Existence of the arithmetic Hilbert leading coefficient in
arbitrary dimension. The two definitions, by maxima and by actual
Grassmann determinants, give the same limit. -/
namespace Bogomolov
open Filter Module Finset Set Real Topology
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F} {r : ℕ}

theorem powerRank_asymptotic (hr : dimension P univ = r) :
    Tendsto (fun n : ℕ => (powerRank P n:ℝ) / (n:ℝ)^r) atTop
      (𝓝 ((projectiveDegree P univ:ℝ) / r.factorial)) := by
  have h := (hilbert_numerical (locus_homogeneous P univ)).degree
  unfold dimension at hr
  rw [hr] at h
  have hl := arith_numerical_asymptotic h
  simp only [← powerRank_hilbert,Int.cast_natCast] at hl
  exact hl

theorem powerRank_leading_pos (hp : ∀ x, P x ≠ 0) [Nonempty X] (r : ℕ) :
    0 < (projectiveDegree P univ:ℝ) / r.factorial := by
  have := projectiveDegree_pos P hp univ_nonempty
  positivity

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

def projectiveVolume (P : X → I → F) :=
  let r := dimension P univ
  (r+1).factorial * limsup
    (fun n : ℕ => seriesDegree (seriesPower P n) / (n:ℝ)^(r+1)) atTop

def projectiveMean (P : X → I → F) := limsup (hilbertMean P) atTop

theorem seriesDegree_bounded (hr : dimension P univ = r) {B : ℝ}
    (hb : ∀ n : ℕ, ∀ i < powerRank P n, seriesMaximum (seriesPower P n) i ≤ n*B) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => seriesDegree (seriesPower P n) / (n:ℝ)^(r+1)) := by
  apply ((powerRank_asymptotic hr).mul_const B).isBoundedUnder_le.mono_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ : seriesDegree (seriesPower P n) ≤ powerRank P n * (n*B) := by
    have h := sum_le_sum (s := range (powerRank P n))
      (fun i hi => hb n i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul] at h
    exact h
  rw [pow_succ]
  apply (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (n:ℝ)^r*n)).trans_eq
  field_simp

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem seriesDegree_error [Nonempty X] (hp : ∀ x, P x ≠ 0) (hr : dimension P univ = r)
    (B : ℝ) (C : ℕ) :
    Tendsto (fun n : ℕ => (powerRank P n * log (powerRank P n) + C*(n:ℝ)^r*B) /
      (n:ℝ)^(r+1)) atTop (𝓝 0) := by
  have h := ((powerRank_asymptotic hr).mul (arith_log_rank_tendsto hp)).add
    (arith_const_div (C*B))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pow_succ]
  field_simp

variable [IsAlgClosed F]

theorem seriesDegree_tendsto (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hr : dimension P univ = r) :
    Tendsto (fun n : ℕ => seriesDegree (seriesPower P n)/(n:ℝ)^(r+1)) atTop
      (𝓝 (projectiveVolume P / (r+1).factorial)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨B,hB,hb⟩ := arith_max_linear hp hi
  obtain ⟨C,hC⟩ := linearSeries_replication hp hi
  rw [hr] at hC
  unfold projectiveVolume
  rw [hr,mul_div_cancel_left₀ _ (by positivity)]
  apply arith_replicated_limit (C := C) _ (fun n => seriesDegree_nonneg _)
    (seriesDegree_bounded hr hb) (seriesDegree_error hp hr B C)
  intro n hn m hm k hk
  rw [← sub_sub]
  exact replication_degree hC hB hb hn hm hk


theorem projected_power_limit (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hr : dimension P univ = r) :
    Tendsto (fun n : ℕ => powerSlope P n / n) atTop
      (𝓝 (projectiveVolume P / (((r:ℝ)+1) * projectiveDegree P univ))) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hD := projectiveDegree_pos P hp hi.1
  have h := (seriesDegree_tendsto hp hi hr).div (powerRank_asymptotic hr)
    (powerRank_leading_pos hp r).ne'
  have he : projectiveVolume P / (r+1).factorial /
      ((projectiveDegree P univ:ℝ)/r.factorial) =
      projectiveVolume P / (((r:ℝ)+1) * projectiveDegree P univ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ := powerRank_pos hp n
  rw [Pi.div_apply,← averageSlope_sum _ h₁]
  change (powerRank P n * powerSlope P n / (n:ℝ)^(r+1)) /
    ((powerRank P n:ℝ)/(n:ℝ)^r) = _
  rw [pow_succ]
  field_simp

theorem hilbertMean_tendsto (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    Tendsto (hilbertMean P) atTop (𝓝 (projectiveMean P)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h := (arith_hilbert_error hp).add (projected_power_limit hp hi rfl)
  simp only [sub_add_cancel,zero_add] at h
  rw [projectiveMean,h.limsup_eq]
  exact h

theorem projectiveVolume_formula (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    projectiveVolume P =
      ((dimension P univ:ℝ)+1) * projectiveDegree P univ * projectiveMean P := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hD := projectiveDegree_pos P hp hi.1
  have h := (arith_hilbert_error hp).add (projected_power_limit hp hi rfl)
  simp only [sub_add_cancel,zero_add] at h
  rw [projectiveMean,h.limsup_eq,mul_div_cancel₀ _ (by positivity)]

theorem powerSlope_tendsto (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    Tendsto (fun n : ℕ => powerSlope P n / n) atTop (𝓝 (projectiveMean P)) := by
  have h := projected_power_limit hp hi rfl
  have hD := projectiveDegree_pos P hp hi.1
  rwa [projectiveVolume_formula hp hi,mul_div_cancel_left₀ _ (by positivity)] at h

end
end Bogomolov
