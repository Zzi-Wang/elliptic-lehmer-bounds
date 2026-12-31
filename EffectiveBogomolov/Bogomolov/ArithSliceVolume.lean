import Bogomolov.ArithSparseLeading
import Bogomolov.ArithSliceGrass
import Bogomolov.ArithVolume

/-! Arithmetic Bézout upper estimate for the actual leading Hilbert
determinant. This works for arbitrary integral projective loci and
arbitrary saturated integral hypersurface sections. -/
namespace Bogomolov
open Filter Set Topology MvPolynomial
noncomputable section

variable {A I K F : Type*} [Field F] [Fintype I] [Fintype K] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] {P : A → I → F}
    {S T : Set A} {r d : ℕ}

def locusVolume (P : A → I → F) (S : Set A) :=
  projectiveVolume (fun x : S => P x)

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem arith_locus_asymptotic (hr : dimension P S = r) :
    Tendsto (fun n : ℕ => (hilbert (locusIdeal P S) n:ℝ) / (n:ℝ)^r)
      atTop (𝓝 ((projectiveDegree P S:ℝ) / r.factorial)) := by
  have h := (hilbert_numerical (locus_homogeneous P S)).degree
  unfold dimension at hr
  rw [hr] at h
  exact arith_numerical_asymptotic h

theorem locusVolume_formula (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible A (zariski P) S) :
    locusVolume P S = ((dimension P S:ℝ)+1) * projectiveDegree P S *
      projectiveMean (fun x : S => P x) := by
  rw [locusVolume,projectiveVolume_formula (fun _ => hp _) (arith_restrict_integral hi)]
  unfold dimension projectiveDegree
  rw [arith_restrict_hilbert]

theorem pieceHeight_tendsto (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible A (zariski P) S)
    (hr : dimension P S = r) :
    Tendsto (fun n : ℕ => pieceHeight P S n / (n:ℝ)^(r+1))
      atTop (𝓝 (locusVolume P S / (r+1).factorial)) := by
  have : Nonempty S := hi.1.to_subtype
  let R := fun x : S => P x
  have h := (arith_locus_asymptotic hr).mul
    (hilbertMean_tendsto (P := R) (fun _ => hp _) (arith_restrict_integral hi))
  rw [locusVolume_formula hp hi,hr,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_assoc,mul_div_mul_left _ _ (by positivity),← div_mul_eq_mul_div]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := evaluation_rank_pos (P := R) (fun _ => hp _) n
  rw [hilbertMean,hilbert_rank,Int.cast_natCast,pow_succ]
  change (Module.finrank F (evaluationSpace R n):ℝ) / (n:ℝ)^r *
    (grassHeight (evaluationSpace R n) / (Module.finrank F (evaluationSpace R n)*n)) =
      grassHeight (evaluationSpace R n) / _
  field_simp

theorem arith_cut_volume (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible A (zariski P) S)
    (hj : @IsIrreducible A (zariski P) T) (ht : T ⊆ S) (hr : dimension P S = r+1)
    (hd : 0 < d) {f : MvPolynomial I F} (hf : f.IsHomogeneous d)
    {x : A} (hx : x ∈ S) (he : eval (P x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T))
    {a : K → F} {m : K → Fin d → I}
    (h : ∀ x ∈ S, eval (P x) f = ∑ t, a t * veronese d (P x) (m t)) :
    locusVolume P T ≤ d * locusVolume P S +
      projectiveDegree P S * (absHeight a + Real.log (Fintype.card K)) := by
  have hr' := (arith_hypersurface_degree hp hi hr hd hf hx he hs).1
  let c := absHeight a + Real.log (Fintype.card K)
  have h₀ := (arith_shift_growth (pieceHeight_tendsto hp hj hr') d).sub
    ((arith_locus_asymptotic hr).mul_const c)
  let g n := pieceHeight P T (n+d) - (hilbert (locusIdeal P S) n:ℝ)*c
  have h₁ : Tendsto (fun n : ℕ => g n / (n:ℝ)^(r+1)) atTop
      (𝓝 (locusVolume P T / (r+1).factorial - projectiveDegree P S / (r+1).factorial*c)) := by
    apply h₀.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [g,sub_div,div_mul_eq_mul_div]
  have h₂ : ∀ᶠ n in atTop, g n ≤ pieceHeight P S (n+d) - pieceHeight P S n := by
    filter_upwards [arith_cut_grass hi ht hf hx he hs h] with n hn
    unfold g c
    linarith
  have h₃ := arith_difference_bound (pieceHeight_tendsto hp hi hr) h₁ hd h₂
  rw [Nat.factorial_succ (r+1),Nat.cast_mul,Nat.cast_succ (r+1)] at h₃
  field_simp at h₃
  unfold c at h₃
  linarith

end
end Bogomolov
