import Bogomolov.ArithCurveSlope

/-! Asymptotics of the rank and of the sum of successive maxima on a
projective curve. All arithmetic quantities use absolute heights. -/
namespace Bogomolov
open Filter Topology Real Set
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}

theorem arith_const_div (c : ℝ) : Tendsto (fun n : ℕ => c/n) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop

theorem powerRank_limit (hd : dimension P univ = 1) :
    Tendsto (fun n : ℕ => (powerRank P n:ℝ)/n) atTop
      (𝓝 (projectiveDegree P univ:ℝ)) := by
  obtain ⟨c,hc⟩ := powerRank_curve hd
  have h := (tendsto_const_nhds (x := (projectiveDegree P univ:ℝ))).add
    (arith_const_div (c:ℝ))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hc,eventually_gt_atTop 0] with n hn hpos
  have he : (powerRank P n:ℝ) = (projectiveDegree P univ:ℝ)*n+c := by exact_mod_cast hn
  rw [he,add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem powerRank_log_limit [Nonempty X] (hp : ∀ x, P x ≠ 0)
    (hd : dimension P univ = 1) :
    Tendsto (fun n : ℕ => log (powerRank P n)/n) atTop (𝓝 0) := by
  obtain ⟨c,R,hR,h⟩ := powerRank_bounds hp hd
  have h₁ : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₂ := (arith_const_div (log R)).add h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
  · exact Eventually.of_forall fun _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
    rw [← add_div,← Real.log_mul hR.ne' (by positivity)]
    exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (powerRank_pos hp n))
      hn.2.1) (Nat.cast_nonneg _)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem curveSlope_nonneg (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible X (zariski P) univ)
    (hd : dimension P univ = 1) : 0 ≤ curveSlope P :=
  ge_of_tendsto' (curveSlope_tendsto hp hi hd)
    (fun n => div_nonneg (powerSlope_nonneg P n) (Nat.cast_nonneg n))

theorem curveSlope_bound (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible X (zariski P) univ)
    (hd : dimension P univ = 1) {B : ℝ}
    (hb : @Dense X (zariski P) {x | absHeight (P x) ≤ B}) : curveSlope P ≤ B := by
  let _ := zariski P
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h := (tendsto_const_nhds (x := B)).add (powerRank_log_limit hp hd)
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto (curveSlope_tendsto hp hi hd) h
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (div_le_div_of_nonneg_right (powerSlope_dense hp continuous_id hb n)
    (Nat.cast_nonneg n)).trans
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem curveVolume_tendsto (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) :
    Tendsto (fun n : ℕ => 2 * seriesDegree (seriesPower P n) / (n:ℝ)^2)
      atTop (𝓝 (curveVolume P)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  apply ((tendsto_const_nhds (x := (2:ℝ))).mul (powerRank_limit hd) |>.mul
    (curveSlope_tendsto hp hi hd)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← averageSlope_sum _ (powerRank_pos hp n)]
  change 2 * ((powerRank P n:ℝ)/n) * (powerSlope P n / n) =
    2 * ((powerRank P n:ℝ) * powerSlope P n) / (n:ℝ)^2
  field_simp

end
end Bogomolov
