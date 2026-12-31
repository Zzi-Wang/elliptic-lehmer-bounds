import Bogomolov.ArithBiFlag

/-! Leading terms along the filtration. The binomial factor arises
from the simplex of vanishing orders, not from arithmetic polynomiality. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

theorem arith_affine_ratio (N : ℕ) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((b*n-N:ℕ):ℝ) / n) atTop (𝓝 (b:ℝ)) := by
  have h := (arith_const_div N).const_sub (b:ℝ)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [Nat.cast_sub (hn.le.trans (Nat.le_mul_of_pos_left n hb)),Nat.cast_mul,sub_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]

theorem arith_flag_limit {u v : ℕ → ℝ} {A B : ℝ} {r k m N b : ℕ}
    (hu : Tendsto (fun n : ℕ => u n / (n:ℝ)^(r+1))
      atTop (𝓝 (A/(r+1).factorial)))
    (hv : Tendsto (fun n : ℕ => v n / (n:ℝ)^(r+k+1))
      atTop (𝓝 (B/(r+k+1).factorial)))
    (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ((b*n-N:ℕ):ℝ)^k * u n ≤ k.factorial*m*v n) :
    ((r+k+1).choose k:ℝ)*b^k*A ≤ m*B := by
  have h₀ := ((arith_affine_ratio N hb).pow k).mul hu
  have h₁ := hv.const_mul ((k.factorial:ℝ)*m)
  have h₂ : (b:ℝ)^k * (A/(r+1).factorial) ≤
      (k.factorial:ℝ)*m*(B/(r+k+1).factorial) := by
    apply le_of_tendsto_of_tendsto h₀ h₁
    filter_upwards [h] with n hn
    rw [div_pow,div_mul_div_comm,← pow_add,← mul_div_assoc,show k+(r+1) = r+k+1 by omega]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ r+k+1 by omega)
  rw [show r+k+1-k = r+1 by omega] at hc
  have h₃ := congrArg Nat.cast (α := ℕ) (β := ℝ) hc
  push_cast at h₃
  field_simp at h₂
  rw [← h₃] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < (k.factorial:ℝ)*(r+1).factorial by positivity)
  linarith

variable {Y I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype J] [IsAlgClosed F] {P : Y → I → F} {Q : Y → J → F}
    {e r k m a b t : ℕ} {S T : Set Y} {c : ℝ}

omit [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I] in
theorem RegularSeries.locus_integral (h : RegularSeries Q P e)
    (hi : @IsIrreducible Y (zariski Q) S) : @IsIrreducible Y (zariski P) S :=
  ⟨hi.1,fun s t hs ht => hi.2 s t (continuous_def.mp h.continuous s hs)
    (continuous_def.mp h.continuous t ht)⟩

theorem biPieceHeight_limit (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (hr : dimension (scaledDiagonal P Q a b) S = r) :
    Tendsto (fun n : ℕ => biPieceHeight P Q S (a*n,b*n) / (n:ℝ)^(r+1)) atTop
      (𝓝 (locusVolume (scaledDiagonal P Q a b) S / (r+1).factorial)) := by
  let R := scaledDiagonal P Q a b
  have hreg : RegularSeries Q R (e*a+1*b) :=
    (h.power a).diagonal ((RegularSeries.refl _).power b)
  have h₀ := pieceHeight_tendsto (scaledDiagonal_nonzero hp hq a b)
    (hreg.locus_integral hi) hr
  apply h₀.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [biPieceHeight,biHeight_ray]
  rfl

omit [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem biRank_limit (hr : dimension (scaledDiagonal P Q a b) S = r) :
    Tendsto (fun n : ℕ =>
      (biRank (arith_slice P S) (arith_slice Q S) (a*n,b*n):ℝ) / (n:ℝ)^r)
      atTop (𝓝 ((projectiveDegree (scaledDiagonal P Q a b) S:ℝ) / r.factorial)) := by
  apply (arith_locus_asymptotic hr).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [biRank_ray,← arith_restrict_hilbert (scaledDiagonal P Q a b) S]
  rfl

theorem correctedHeight_limit (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S)
    (hr : dimension (scaledDiagonal P Q a b) S = r) (c : ℝ) :
    Tendsto (fun n : ℕ => correctedHeight P Q S c (a*n,b*n) / (n:ℝ)^(r+1)) atTop
      (𝓝 ((locusVolume (scaledDiagonal P Q a b) S +
        ((r:ℝ)+1)*b*c*projectiveDegree (scaledDiagonal P Q a b) S)/(r+1).factorial)) := by
  have h₀ := (biPieceHeight_limit h hp hq hi hr).add ((biRank_limit hr).const_mul (c*b))
  have h₁ (A B : ℝ) : A / (r+1).factorial + c*b*(B/r.factorial) =
      (A+((r:ℝ)+1)*b*c*B)/(r+1).factorial := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [h₁] at h₀
  apply h₀.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [correctedHeight,pow_succ]
  simp only [Nat.cast_mul]
  field_simp

end
end Bogomolov
