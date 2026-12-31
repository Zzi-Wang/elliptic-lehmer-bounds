import Bogomolov.ArithCurveLimit
import Bogomolov.ArithSplit

/-! Hodge inequality for the arithmetic volume of two projective series
on an integral curve. Their mixed term is defined by polarization of
the volume of their common Segre embedding. -/
namespace Bogomolov
open Filter Topology Set MvPolynomial Real
noncomputable section

variable {X I J F : Type*} [Field F] {P : X → I → F} {Q : X → J → F}

theorem diagonalSeries_left (hq : ∀ x, Q x ≠ 0) :
    @Continuous X X (zariski (diagonalSeries P Q)) (zariski P) id := by
  apply chart_continuous
  intro x
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hq x)
  refine ⟨1,fun i => MvPolynomial.X (i,j),fun y => Q y j,
    fun _ => isHomogeneous_X F _,hj,fun y => ?_⟩
  funext i
  simp [diagonalSeries,outerVector,mul_comm]

theorem diagonalSeries_right (hp : ∀ x, P x ≠ 0) :
    @Continuous X X (zariski (diagonalSeries P Q)) (zariski Q) id := by
  apply chart_continuous
  intro x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
  refine ⟨1,fun j => MvPolynomial.X (i,j),fun y => P y i,
    fun _ => isHomogeneous_X F _,hi,fun y => ?_⟩
  funext j
  simp [diagonalSeries,outerVector]

theorem diagonalSeries_irreducible (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ) :
    @IsIrreducible X (zariski P) univ ∧ @IsIrreducible X (zariski Q) univ := by
  have h₁ := continuous_def.mp (diagonalSeries_left (P := P) hq)
  have h₂ := continuous_def.mp (diagonalSeries_right (Q := Q) hp)
  constructor
  · exact ⟨hi.1,fun s t hs ht => hi.2 s t (h₁ s hs) (h₁ t ht)⟩
  · exact ⟨hi.1,fun s t hs ht => hi.2 s t (h₂ s hs) (h₂ t ht)⟩

variable [Fintype I] [Fintype J]

theorem powerRank_mixed_log [Nonempty X] (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1) :
    Tendsto (fun n => log ((powerRank P n:ℝ) * powerRank Q n) / n) atTop (𝓝 0) := by
  have h := (powerRank_log_limit hp hd).add (powerRank_log_limit hq he)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by dsimp only;rw [log_mul (Nat.cast_ne_zero.mpr
    (powerRank_pos hp n).ne') (Nat.cast_ne_zero.mpr (powerRank_pos hq n).ne'),add_div]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem curveVolume_mixed (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1)
    (hf : dimension (diagonalSeries P Q) univ = 1) :
    2 * ((projectiveDegree P univ:ℝ) + projectiveDegree Q univ) *
      (curveSlope P + curveSlope Q) ≤ curveVolume (diagonalSeries P Q) := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace X := ⟨hi.2⟩
  have : IrreducibleSpace X := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  have hR : ∀ x, diagonalSeries P Q x ≠ 0 := fun x => outerVector_ne (hp x) (hq x)
  obtain ⟨hi₁,hi₂⟩ := diagonalSeries_irreducible hp hq hi
  have h₁ := ((powerRank_limit hd).add (powerRank_limit he)).sub (arith_const_div 1)
  have h₂ := ((curveSlope_tendsto hp hi₁ hd).add (curveSlope_tendsto hq hi₂ he)).sub
    (powerRank_mixed_log hp hq hd he)
  rw [sub_zero] at h₁ h₂
  have h₃ := ((tendsto_const_nhds (x := (2:ℝ))).mul h₁).mul h₂
  apply le_of_tendsto_of_tendsto h₃ (curveVolume_tendsto hR hi hf)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := powerSlope_mixed hp hq (diagonalSeries_left hq) (diagonalSeries_right hp) n
  rw [← averageSlope_sum _ (powerRank_pos hR n)]
  change _ ≤ 2 * ((powerRank (diagonalSeries P Q) n:ℝ) *
    powerSlope (diagonalSeries P Q) n) / (n:ℝ)^2
  rw [← add_div,← sub_div,← add_div,← sub_div]
  field_simp
  linarith


def mixedCurveVolume (P : X → I → F) (Q : X → J → F) :=
  (curveVolume (diagonalSeries P Q) - curveVolume P - curveVolume Q) / 2

theorem curveVolume_index (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1)
    (hf : dimension (diagonalSeries P Q) univ = 1) :
    (projectiveDegree Q univ:ℝ)^2 * curveVolume P +
      (projectiveDegree P univ:ℝ)^2 * curveVolume Q ≤
      2 * (projectiveDegree P univ:ℝ) * projectiveDegree Q univ * mixedCurveVolume P Q := by
  have h := curveVolume_mixed hp hq hi hd he hf
  have hj : 0 < (projectiveDegree P univ:ℝ) := by exact_mod_cast projectiveDegree_pos P hp hi.1
  have hk : 0 < (projectiveDegree Q univ:ℝ) := by exact_mod_cast projectiveDegree_pos Q hq hi.1
  unfold mixedCurveVolume curveVolume
  unfold curveVolume at h
  linarith [mul_le_mul_of_nonneg_left h (mul_pos hj hk).le]

theorem curveVolume_primitive (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1)
    (hf : dimension (diagonalSeries P Q) univ = 1)
    {a b : ℝ} (hab : a * (projectiveDegree P univ:ℝ) + b * projectiveDegree Q univ = 0) :
    a^2 * curveVolume P + 2*a*b * mixedCurveVolume P Q + b^2 * curveVolume Q ≤ 0 := by
  have h := curveVolume_index hp hq hi hd he hf
  have hj : 0 < (projectiveDegree P univ:ℝ) := by exact_mod_cast projectiveDegree_pos P hp hi.1
  apply le_of_mul_le_mul_left _ (pow_pos hj 2)
  rw [mul_zero]
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have h₂ := congrArg (fun x : ℝ => x ^ 2 * curveVolume P)
    (add_eq_zero_iff_eq_neg.mp hab)
  have h₃ := congrArg (fun x : ℝ => x * 2*b*projectiveDegree P univ*mixedCurveVolume P Q)
    hab
  linarith

theorem curveVolume_equal_degree (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1)
    (hf : dimension (diagonalSeries P Q) univ = 1)
    (hdeg : projectiveDegree P univ = projectiveDegree Q univ) :
    2 * (curveVolume P + curveVolume Q) ≤ curveVolume (diagonalSeries P Q) := by
  have h := curveVolume_primitive hp hq hi hd he hf (a := 1) (b := -1) (by rw [hdeg];ring)
  unfold mixedCurveVolume at h
  linarith

end
end Bogomolov
