import Bogomolov.ArithBlockSlope
import Bogomolov.ArithVolume

/-! Normalized Hilbert determinant comparison for an arbitrary finite
homogeneous projection, including projections of degree greater than one. -/
namespace Bogomolov
open Filter Set Real Topology
noncomputable section
variable {X I J T F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F} {d : ℕ}

theorem powerRank_shift_limit [Nonempty X] (hp : ∀ x, P x ≠ 0) (k : ℕ) :
    Tendsto (fun n => (powerRank P (k+n):ℝ) / powerRank P n) atTop (𝓝 1) := by
  let r := dimension P univ
  have hd : ∀ᶠ n in atTop,
      diff r (fun i => hilbert (locusIdeal P univ) (i+k)) n = projectiveDegree P univ := by
    simp_rw [diff_shift]
    exact (tendsto_add_atTop_nat k).eventually (hilbert_numerical (locus_homogeneous _ _)).degree
  have h := (arith_numerical_asymptotic hd).div (powerRank_asymptotic (P := P) (r := r) rfl)
    (powerRank_leading_pos hp r).ne'
  rw [div_self (powerRank_leading_pos hp r).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,← powerRank_hilbert,Int.cast_natCast,Nat.add_comm k]
  field_simp

theorem arith_affine_dilation {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun n => u n / n) atTop (𝓝 L)) (hd : 0 < d) (N : ℕ) :
    Tendsto (fun n => u (n*d+N) / n) atTop (𝓝 (d*L)) := by
  have h : Tendsto (fun n => n*d+N) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hd).trans (Nat.le_add_right _ _))
      tendsto_id
  have h' := ((arith_const_div N).const_add (d:ℝ)).mul (hu.comp h)
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul]
  field_simp

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype T] {A : I × T → F}
    {u : I → T → Fin d → J}

theorem expansionCost_tendsto [Nonempty X] (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hd : 0 < d) (A : I × T → F) :
    Tendsto (fun n => expansionCost P Q A d n / n) atTop
      (𝓝 (absHeight A + log (Fintype.card T))) := by
  have h := ((arith_log_rank_tendsto hp).const_add (absHeight A + log (Fintype.card T))).add
    (arith_dilation_limit (arith_log_rank_tendsto hq) hd)
  rw [mul_zero,add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold expansionCost
  rw [add_div,add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem ProjectiveExpansion.block_slope [Nonempty X] {N k : ℕ} {s : Finset (Fin N → J)}
    (h : ProjectiveExpansion P (seriesPower Q d) A u) (hp : ∀ x, P x ≠ 0)
    (hq : ∀ x, Q x ≠ 0) (ht : 0 < s.card)
    (hs : FreeBlock (linearSeries P) (monomialColumns Q N) s) (n : ℕ)
    (hn : powerRank Q (d*n+N) ≤ s.card * powerRank P (k+n)) :
    powerSlope P n / n - expansionCost P Q A d n / n ≤
      ((powerRank P (k+n):ℝ) / powerRank P n) * (powerSlope Q (n*d+N) / n) := by
  have h₁ := powerRank_pos hp n
  have h₂ := powerRank_pos hq (n*d+N)
  have he := h.block_degree hp hs n
  rw [← averageSlope_sum _ h₁,← averageSlope_sum _ h₂] at he
  change (s.card:ℝ) * (powerRank P n * powerSlope P n - powerRank P n *
    expansionCost P Q A d n) ≤ powerRank Q (n*d+N) * powerSlope Q (n*d+N) at he
  rw [Nat.mul_comm d n] at hn
  have hn' : (powerRank Q (n*d+N):ℝ) ≤ (s.card:ℝ) * powerRank P (k+n) := by
    exact_mod_cast hn
  have hb := he.trans (mul_le_mul_of_nonneg_right hn' (powerSlope_nonneg _ _))
  rw [mul_assoc (s.card:ℝ) (powerRank P (k+n):ℝ) _] at hb
  have hl := le_of_mul_le_mul_left hb (Nat.cast_pos.mpr ht)
  rw [← sub_div,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr h₁)]
  linarith

variable [IsAlgClosed F]

theorem projectiveMean_nonneg (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible X (zariski P) univ) :
    0 ≤ projectiveMean P :=
  ge_of_tendsto (powerSlope_tendsto hp hi) (Eventually.of_forall fun _ =>
    div_nonneg (powerSlope_nonneg _ _) (Nat.cast_nonneg _))

theorem ProjectiveExpansion.mean_bound (h : ProjectiveExpansion P (seriesPower Q d) A u)
    (hd : 0 < d) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hj : @IsIrreducible X (zariski Q) univ)
    (hs : SeriesSaturated (linearSeries Q) (linearSeries P) d) :
    projectiveMean P ≤ d * projectiveMean Q + (absHeight A + log (Fintype.card T)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hu := h.series_le
  rw [linearSeries_pow] at hu
  obtain ⟨N,k,s,ht,hf,hk⟩ := finite_projection_blocks hj hq hu hs
  have hleft := (powerSlope_tendsto hp hi).sub (expansionCost_tendsto hp hq hd A)
  have hright := (powerRank_shift_limit hp k).mul
    (arith_affine_dilation (powerSlope_tendsto hq hj) hd N)
  rw [one_mul] at hright
  rw [← sub_le_iff_le_add]
  exact le_of_tendsto_of_tendsto' hleft hright fun n => h.block_slope hp hq ht hf n (hk n).2

end
end Bogomolov
