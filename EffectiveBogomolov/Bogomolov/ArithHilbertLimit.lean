import Bogomolov.ArithAbsoluteSiegel
import Bogomolov.ArithChartDescent
import Bogomolov.ArithHilbertBridge
import Bogomolov.ArithMeanDilation

/-! The Hilbert determinant and the sums of section maxima have
identical normalized asymptotics in any dimension. In dimension one
this gives an actual limit for the Hilbert determinant. -/
namespace Bogomolov
open Filter Module Set Real Topology
noncomputable section

theorem arith_numerical_bound {f : ℕ → ℤ} (h : Numerical f) :
    ∃ r : ℕ, ∀ᶠ n in atTop, f n ≤ (n:ℤ)^r := by
  obtain ⟨r,hr⟩ := h
  let g (n : ℕ) := (n.choose r:ℤ)
  have hg : diff r g = fun _ => 1 := by
    simpa only [diff,g,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one] using
      (fwdDiff_iter_choose (R := ℤ) 0 r)
  have h' : ∀ᶠ n in atTop, 0 < diff r (fun n => g n - f n) n := by
    filter_upwards [hr] with n hn
    rw [diff_sub,hg,hn,sub_zero]
    exact one_pos
  refine ⟨r,?_⟩
  filter_upwards [arith_pos_descend h'] with n hn
  exact (sub_pos.mp hn).le.trans (by unfold g;exact_mod_cast Nat.choose_le_pow n r)

variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}

theorem arith_log_rank_tendsto [Nonempty X] (hp : ∀ x, P x ≠ 0) :
    Tendsto (fun n => log (powerRank P n) / n) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := arith_numerical_bound (hilbert_numerical (locus_homogeneous P univ))
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₀ := ht.const_mul (r:ℝ)
  rw [mul_zero] at h₀
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg n)) ?_ h₀
  filter_upwards [hr] with n hn
  rw [← powerRank_hilbert] at hn
  rw [← mul_div_assoc,← log_pow]
  exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (powerRank_pos hp n))
    (by exact_mod_cast hn)) (Nat.cast_nonneg _)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem arith_uniform_siegel [Nonempty X] (hp : ∀ x, P x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      hilbertMean P n ≤ powerSlope P n / n + (log (powerRank P n) + C) / n := by
  obtain ⟨K,⟨hK⟩,h⟩ := arith_series_charts P
  refine ⟨siegelConstant K F,siegelConstant_nonneg K F,fun n hn => ?_⟩
  obtain ⟨b⟩ := h n
  have he := b.average_estimate (powerRank_pos hp n)
  rw [hilbertMean,← div_div]
  rw [← add_div]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

theorem arith_hilbert_error [Nonempty X] (hp : ∀ x, P x ≠ 0) :
    Tendsto (fun n : ℕ => hilbertMean P n - powerSlope P n/n) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := arith_uniform_siegel hp
  have ht := arith_log_rank_tendsto hp
  have h₁ := ht.neg
  have h₂ := ht.add (arith_const_div C)
  rw [neg_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [eventually_gt_atTop 0] with n hn
    linarith [powerSlope_hilbert hp hn]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div]
    linarith [hC n hn]

theorem arith_hilbert_curve (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) :
    Tendsto (hilbertMean P) atTop (𝓝 (curveSlope P)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h := (arith_hilbert_error hp).add (curveSlope_tendsto hp hi hd)
  simpa only [sub_add_cancel,zero_add] using h

end
end Bogomolov
