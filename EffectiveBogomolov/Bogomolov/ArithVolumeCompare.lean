import Bogomolov.ArithProjectionLimit
import Bogomolov.ArithDenseVolume

/-! Arithmetic and geometric upper comparison for a linear projection
preserving dimension. No assumptions on the degree of its fibres. -/
namespace Bogomolov
open Set Filter Topology Real
noncomputable section

variable {Y I J T F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype T]
    {P : Y → I → F} {Q : Y → J → F} {r : ℕ} {a : I × T → F} {u : I → T → J}

omit [Fintype I] [Fintype J] in
theorem ProjectiveExpansion.slice (h : ProjectiveExpansion P Q a u) (S : Set Y) :
    ProjectiveExpansion (arith_slice P S) (arith_slice Q S) a u :=
  fun x i => h x i

theorem series_degree_le (h : linearSeries P ≤ linearSeries Q)
    (hd : dimension P univ = dimension Q univ) :
    projectiveDegree P univ ≤ projectiveDegree Q univ := by
  have hp := (hilbert_numerical (locus_homogeneous P univ)).degree
  have hq := (hilbert_numerical (locus_homogeneous Q univ)).degree
  unfold dimension at hd
  rw [hd] at hp
  apply arith_parallel_le hp hq
  intro n
  rw [← powerRank_hilbert,← powerRank_hilbert,powerRank_series,powerRank_series]
  have : Module.Finite F ↥((linearSeries Q)^n : Submodule F (Y → F)) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (linearSeries_finite Q)).pow _)
  exact Int.ofNat_le.mpr (Submodule.finrank_mono (pow_le_pow_left h n))

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [Fintype J] in
theorem ProjectiveExpansion.error_limit [Nonempty Y] (h : ProjectiveExpansion P Q a u)
    (hp : ∀ x, P x ≠ 0) (hd : dimension P univ = r) :
    Tendsto (fun n : ℕ => arithRank (seriesPower P n) *
      (absHeight (expansionPower a n) +
        log (arithRank (seriesPower P n) * Fintype.card (Fin n → T))) / (n:ℝ)^(r+1))
      atTop (𝓝 ((projectiveDegree P univ:ℝ)/r.factorial *
        (absHeight a + log (Fintype.card T)))) := by
  have ha := h.coeff_ne hp
  have : Nonempty T := by
    obtain ⟨⟨_,t⟩,_⟩ := Function.ne_iff.mp ha
    exact ⟨t⟩
  have h₁ := (powerRank_asymptotic hd).mul
    ((arith_log_rank_tendsto hp).const_add (absHeight a + log (Fintype.card T)))
  rw [add_zero] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₀ : arithRank (seriesPower P n) ≠ 0 := (powerRank_pos hp n).ne'
  rw [expansionPower_height ha,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    log_mul (Nat.cast_ne_zero.mpr h₀) (by positivity),log_pow,pow_succ]
  unfold powerRank
  field_simp
  ring

variable [IsAlgClosed F]

theorem ProjectiveExpansion.volume (h : ProjectiveExpansion P Q a u)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hP : dimension P univ = r) (hQ : dimension Q univ = r) :
    projectiveVolume P ≤ projectiveVolume Q +
      ((r:ℝ)+1) * projectiveDegree Q univ * (absHeight a + log (Fintype.card T)) := by
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨hi₁,hi₂⟩ := diagonalSeries_irreducible hp hq hi
  have h₁ := seriesDegree_tendsto hp hi₁ hP
  have h₂ := (seriesDegree_tendsto hq hi₂ hQ).add (h.error_limit hp hP)
  have h₃ : projectiveVolume P / (r+1).factorial ≤
      projectiveVolume Q / (r+1).factorial +
        (projectiveDegree P univ:ℝ)/r.factorial * (absHeight a + log (Fintype.card T)) := by
    apply le_of_tendsto_of_tendsto' h₁ h₂
    intro n
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (h.power n).degree ((h.power n).coeff_ne (fun x => veronese_ne _ (hp x)))
  have h₄ : (projectiveDegree P univ:ℝ) ≤ projectiveDegree Q univ := by
    exact_mod_cast series_degree_le h.series_le (hP.trans hQ.symm)
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ (r:ℝ)+1 by positivity)) (add_nonneg (absHeight_nonneg a)
      (Real.log_natCast_nonneg (Fintype.card T)))
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h₃
  field_simp at h₃
  linarith

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [Fintype J] in
theorem ProjectiveExpansion.regular (h : ProjectiveExpansion P Q a u) :
    RegularSeries Q P 1 := by
  intro x
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  rw [one_mul,pow_one]
  exact h.series_le (coordinate_section P i)

theorem ProjectiveExpansion.locus_volume (h : ProjectiveExpansion P Q a u)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) {S : Set Y}
    (hi : @IsIrreducible Y (zariski Q) S)
    (hP : dimension P S = r) (hQ : dimension Q S = r) :
    locusVolume P S ≤ locusVolume Q S +
      ((r:ℝ)+1)*projectiveDegree Q S*(absHeight a + log (Fintype.card T)) := by
  have h₁ := (h.slice S).regular
  have h₂ := (h₁.diagonal (RegularSeries.refl _)).irreducible (arith_restrict_integral hi)
  have h₃ := (h.slice S).volume (fun _ => hp _) (fun _ => hq _) h₂
    ((slice_dimension P S).trans hP) ((slice_dimension Q S).trans hQ)
  rw [slice_degree] at h₃
  exact h₃

end
end Bogomolov
