import Bogomolov.ArithBiVolume
import Bogomolov.ArithCanonicalCurve

/-! Height bounds from dense families of points and the first
geometric degree, without assuming an arithmetic intersection product. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {X Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F} {S T : Set Y} {e a b r : ℕ}

omit [Fintype I] in
theorem RegularSeries.slice_continuous (h : RegularSeries Q P e) (S : Set Y) :
    @Continuous S S (subZariski Q S) (zariski (arith_slice P S)) id := by
  rw [continuous_def]
  intro U hU
  exact continuous_def.mp (arith_restrict_continuous Q S) U
    (continuous_def.mp (h.pull (Subtype.val : S → Y)).continuous U hU)

theorem RegularSeries.scaled_univ_degree [Infinite F] (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) univ)
    (ha : 0 < a) (hb : 0 < b) :
    (projectiveDegree (scaledDiagonal P Q a b) univ:ℝ) ≤
      ((a:ℝ)*projectiveMixed P Q 1/projectiveDegree Q univ + b)^dimension Q univ *
        projectiveDegree Q univ := by
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hj := (h.diagonal (RegularSeries.refl Q)).irreducible hi
  obtain ⟨_,hc⟩ := h.rational
  have hD := projectiveMixed_right hp hq hj hc
  have hpos : 0 < projectiveMixed P Q 0 := by rw [hD];exact projectiveDegree_pos Q hq hi.1
  have hd := h.diagonal_dimension hq hp hi
  have ht := projectiveMixed_majorant hp hq hj hd hpos (show 0 ≤ (a:ℝ)/b by positivity)
  rw [hD] at ht
  rw [scaledDiagonal_formula hp hq hj ha hb,hd]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (b:ℝ)^dimension Q univ)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_add,← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),
    mul_one,mul_div_assoc]

theorem RegularSeries.scaled_degree [Infinite F] (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (ha : 0 < a) (hb : 0 < b) :
    (projectiveDegree (scaledDiagonal P Q a b) S:ℝ) ≤
      ((a:ℝ)*firstDegree P Q S/projectiveDegree Q S + b)^dimension Q S * projectiveDegree Q S := by
  have hu : RegularSeries (arith_slice Q S) (arith_slice P S) e := h.pull _
  have ho := hu.scaled_univ_degree (fun _ => hp _) (fun _ => hq _)
    (arith_restrict_integral hi) ha hb
  have he : scaledDiagonal (arith_slice P S) (arith_slice Q S) a b =
      arith_slice (scaledDiagonal P Q a b) S := rfl
  rw [he,slice_degree,slice_degree,slice_dimension] at ho
  exact ho

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] {B : ℝ}

theorem projectiveMean_dense (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) univ)
    (hb : @Dense Y (zariski P) {x | absHeight (P x) ≤ B}) :
    projectiveMean P ≤ B := by
  let _ := zariski P
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h := (arith_log_rank_tendsto hp).const_add B
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto (powerSlope_tendsto hp hi) h
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (div_le_div_of_nonneg_right (powerSlope_dense hp continuous_id hb n)
    (Nat.cast_nonneg _)).trans_eq
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem RegularSeries.locusVolume_dense (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    {D : Set S} (hd : @Dense S (subZariski Q S) D)
    (hb : ∀ x ∈ D, absHeight (P x) ≤ B) :
    locusVolume P S ≤ ((dimension P S:ℝ)+1)*projectiveDegree P S*B := by
  have h₁ := h.locus_integral hi
  have h₂ := projectiveDegree_pos P hp hi.1
  rw [locusVolume_formula hp h₁]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply projectiveMean_dense (fun _ => hp _) (arith_restrict_integral h₁)
  exact arith_dense_transfer (h.slice_continuous S) hd (fun _ hx => hb _ hx)

omit [IsAlgClosed F] in
theorem scaledDiagonal_height (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (a b : ℕ) (x : Y) :
    absHeight (scaledDiagonal P Q a b x) = a*absHeight (P x) + b*absHeight (Q x) := by
  rw [scaledDiagonal,diagonalSeries,outer_height (show seriesPower P a x ≠ 0 from
    veronese_ne _ (hp x)) (show seriesPower Q b x ≠ 0 from veronese_ne _ (hq x))]
  unfold seriesPower veronese
  rw [absHeight_tensor _ (hp x),absHeight_tensor _ (hq x)]

end
end Bogomolov
