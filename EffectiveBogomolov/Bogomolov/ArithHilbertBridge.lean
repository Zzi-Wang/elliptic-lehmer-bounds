import Bogomolov.ArithDeterminant
import Bogomolov.ArithCurveLimit

/-! Comparing curve slopes with the determinant height of the
homogeneous coordinate ring. -/
namespace Bogomolov
open Set Filter Module MvPolynomial Real
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : X → I → F}

theorem powerSlope_hilbert [Nonempty X] (hp : ∀ x, P x ≠ 0) {n : ℕ} (hn : 0 < n) :
    powerSlope P n / n - log (powerRank P n) / n ≤ hilbertMean P n := by
  have hr := powerRank_pos hp n
  have hc := seriesDegree_grass (seriesPower P n) hr
  have h := log_factorial_bound (show powerRank P n ≤ (powerRank P n)^1 by simp)
  rw [Nat.cast_one,mul_one] at h
  rw [← averageSlope_sum _ hr] at hc
  change (powerRank P n:ℝ) * powerSlope P n ≤
    grassHeight (evaluationSpace P n) + log (powerRank P n).factorial at hc
  change _ ≤ grassHeight (evaluationSpace P n) / (powerRank P n * (n:ℝ))
  field_simp
  linarith

variable [IsAlgClosed F]

theorem cone_small_samples (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    ∃ B : ℝ, ∃ S : Set (I → F), (∀ z ∈ S, z ≠ 0 ∧ absHeight z ≤ B) ∧
      ∀ n : ℕ, evaluationSpace (fun z : S => z.val) n = evaluationSpace P n := by
  have := locus_prime hi
  obtain ⟨B,hB⟩ := affine_bounded (locusIdeal P univ)
  let S := {z : I → F | (∀ p ∈ locusIdeal P univ, eval z p = 0) ∧ z ≠ 0 ∧ absHeight z ≤ B}
  refine ⟨B,S,fun _ h => h.2,fun n => le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact cone_evaluation z.prop.1 n
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change veronese n (P x) ∈ evaluationSpace (fun z : S => z.val) n
    by_contra he
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem he
    obtain ⟨p,_,heq⟩ := dual_veronese n f
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp (hp x)
    have hn : p * MvPolynomial.X i ∉ locusIdeal P univ := by
      intro h
      have h' := locus_eval P h (mem_univ x)
      rw [map_mul,eval_X,heq] at h'
      exact mul_ne_zero hf hi' h'
    obtain ⟨z,hz,hz',hb⟩ := hB _ hn
    rw [map_mul,eval_X,heq] at hz'
    have hs : z ∈ S := ⟨hz,Function.ne_iff.mpr ⟨i,right_ne_zero_of_mul hz'⟩,hb⟩
    exact left_ne_zero_of_mul hz'
      (LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨⟨z,hs⟩,rfl⟩)))

theorem hilbertMean_bounded (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    IsBoundedUnder (· ≤ ·) atTop (hilbertMean P) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨B,S,hS,he⟩ := cone_small_samples hp hi
  refine ⟨B + log (Fintype.card I),?_⟩
  change ∀ᶠ n in atTop, hilbertMean P n ≤ _
  filter_upwards [eventually_gt_atTop 0] with n hn
  let v := fun x : S => veronese n x.val
  have hv (x : S) : v x ≠ 0 := veronese_ne n (hS _ x.prop).1
  have hb (x : S) : absHeight (v x) ≤ n*B := by
    unfold v veronese
    rw [absHeight_tensor _ (hS _ x.prop).1]
    exact mul_le_mul_of_nonneg_left (hS _ x.prop).2 (Nat.cast_nonneg _)
  have h := grassHeight_bound _ v hv (he n) hb
  have hr := evaluation_rank_pos hp n
  have h' := log_factorial_bound (evaluation_rank_le P n)
  rw [hilbertMean,div_le_iff₀ (by positivity)]
  linarith

theorem curveSlope_hilbert (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) :
    curveSlope P ≤ liminf (hilbertMean P) atTop := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h := (curveSlope_tendsto hp hi hd).sub (powerRank_log_limit hp hd)
  rw [sub_zero] at h
  obtain ⟨M,hM⟩ := hilbertMean_bounded hp hi
  rw [← h.liminf_eq]
  exact liminf_le_liminf ((eventually_gt_atTop 0).mono fun _ hn => powerSlope_hilbert hp hn)
    h.isBoundedUnder_ge (isCoboundedUnder_ge_of_eventually_le _ (show ∀ᶠ n in atTop,
      hilbertMean P n ≤ M from hM))

end
end Bogomolov
