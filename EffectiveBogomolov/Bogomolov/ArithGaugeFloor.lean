import Bogomolov.ArithGaugeProduct

/-! A one-sided asymptotic determinant estimate suffices for the
weighted product inequality. The comparison with an unweighted
reference is allowed a uniform error per tensor degree. -/
namespace Bogomolov
open Set Filter Topology Real
noncomputable section

variable {X I J K F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Fintype I] [Fintype J] [Field K] [NumberField K]
    {P : X → I → F} {Q : X → J → F} {σ : K →+* F}
    {C : ∀ n, SeriesChart (seriesPower P n) σ}
    {G G₀ : ∀ n, ConjugateGauge K (Fin (powerRank P n))}
    {δ L : ℝ}

def GaugeFloor (C : ∀ n, SeriesChart (seriesPower P n) σ)
    (G : ∀ n, ConjugateGauge K (Fin (powerRank P n))) (L : ℝ) :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 L) ∧ ∀ᶠ n in atTop,
    f n ≤ archDetShift (C n).table (G n)/(n:ℝ)^2

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem gaugeFloor_of_change (hd : dimension P univ = 1)
    (h₀ : ∀ᶠ n : ℕ in atTop, -(n:ℝ)*powerRank P n*δ ≤ archDetShift (C n).table (G₀ n))
    (h : Tendsto (fun n : ℕ =>
      (archDetShift (C n).table (G n)-archDetShift (C n).table (G₀ n))/(n:ℝ)^2)
      atTop (𝓝 L)) :
    GaugeFloor C G (L-δ*projectiveDegree P univ) := by
  have h₁ := h.sub ((powerRank_limit hd).const_mul δ)
  refine ⟨_,h₁,?_⟩
  filter_upwards [h₀,eventually_gt_atTop 0] with n hn hn'
  field_simp
  linarith

theorem GaugeFloor.mean (hf : GaugeFloor C G L) (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (projectiveMean P + L/projectiveDegree P univ)) ∧
      ∀ᶠ n in atTop, f n ≤ (C n).weightedMean (G n) / n := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨g,hg,hg'⟩ := hf
  have hD := projectiveDegree_pos P hp hi.1
  have h₁ := (hilbertMean_tendsto hp hi).add
    (hg.div (powerRank_limit hd) (by positivity))
  refine ⟨_,h₁,?_⟩
  filter_upwards [hg',eventually_gt_atTop 0] with n hn hn'
  have hr := powerRank_pos hp n
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right hn
    (by positivity : 0 ≤ (powerRank P n:ℝ)/n))).trans_eq
  change grassHeight (evaluationSpace P n) / (powerRank P n * (n:ℝ)) +
    (archDetShift (C n).table (G n)/(n:ℝ)^2) / (powerRank P n / (n:ℝ)) =
    (grassHeight (evaluationSpace P n) + archDetShift (C n).table (G n)) / powerRank P n / n
  field_simp

variable {D : ∀ n, SeriesChart (seriesPower Q n) σ}
    {H : ∀ n, ConjugateGauge K (Fin (powerRank Q n))} {M : ℝ}

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem gauge_error_limit [Nonempty X] (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (C W : ℝ) :
    Tendsto (fun n : ℕ => (2*log (powerRank P n)+2*log (powerRank Q n)+2*C+W)/n)
      atTop (𝓝 0) := by
  have h₀ := (((arith_log_rank_tendsto hp).const_mul 2).add
    ((arith_log_rank_tendsto hq).const_mul 2)).add (arith_const_div (2*C+W))
  simp only [mul_zero,zero_add] at h₀
  exact h₀.congr' (Eventually.of_forall fun n => by dsimp only;ring)

theorem GaugeFloor.curve_bound (hf : GaugeFloor C G L) (hg : GaugeFloor D H M)
    (h : ∀ᶠ n in atTop, GaugeProduct (C n) (D n) (G n) (H n) δ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hP : dimension P univ = 1) (hQ : dimension Q univ = 1)
    (hd : dimension (diagonalSeries P Q) univ = 1) :
    ((projectiveDegree P univ:ℝ)+projectiveDegree Q univ) *
      (projectiveMean P + L/projectiveDegree P univ +
        (projectiveMean Q + M/projectiveDegree Q univ) - δ) ≤
      projectiveVolume (diagonalSeries P Q)/2 := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨hi₁,hi₂⟩ := diagonalSeries_irreducible hp hq hi
  obtain ⟨f,hf,hf'⟩ := hf.mean hp hi₁ hP
  obtain ⟨g,hg,hg'⟩ := hg.mean hq hi₂ hQ
  obtain ⟨B,_,hb⟩ := arith_max_linear (diagonal_nonzero hp hq) hi
  have hb' (n) := hb n 0 (powerRank_pos (diagonal_nonzero hp hq) n)
  let V := projectiveVolume (diagonalSeries P Q)/2
  let E := weightedSiegelConstant K F
  let W := absHeight (gaugeWeights σ)
  have h₀ := ((powerRank_limit hP).add (powerRank_limit hQ)).sub (arith_const_div 1)
  have h₁ := ((hf.add hg).sub_const δ).sub (gauge_error_limit hp hq E W)
  have h₂ := (arith_const_div B).add_const V
  rw [sub_zero] at h₀ h₁
  rw [zero_add] at h₂
  apply le_of_tendsto_of_tendsto (h₀.mul h₁) h₂
  filter_upwards [h,hf',hg',eventually_gt_atTop 0] with n hn hfn hgn hn'
  have ht := hn.mean_bound hp hq hi hd hb' hn'
  let A := (powerRank P n:ℝ) + powerRank Q n - 1
  let κ := 2*log (powerRank P n)+2*log (powerRank Q n)+2*E+W
  have hA : 0 ≤ A := by
    have ht' : (1:ℝ) ≤ powerRank P n := by exact_mod_cast powerRank_pos hp n
    unfold A
    linarith [Nat.cast_nonneg (α := ℝ) (powerRank Q n)]
  rw [← add_div,← sub_div]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub (add_le_add hfn hgn) le_rfl) le_rfl)
    (div_nonneg hA (Nat.cast_nonneg _)))
  change A * ((C n).weightedMean (G n) + (D n).weightedMean (H n)-n*δ-κ) ≤
    n*B + (n:ℝ)^2*V at ht
  change A / n * ((C n).weightedMean (G n)/n + (D n).weightedMean (H n)/n - δ - κ/n) ≤
    B/n + V
  field_simp
  linarith

theorem GaugeFloor.index (hf : GaugeFloor C G L) (hg : GaugeFloor D H M)
    (h : ∀ᶠ n in atTop, GaugeProduct (C n) (D n) (G n) (H n) δ)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hP : dimension P univ = 1) (hQ : dimension Q univ = 1)
    (hd : dimension (diagonalSeries P Q) univ = 1) :
    2*projectiveVolume P + 2*projectiveVolume Q - projectiveVolume (diagonalSeries P Q) +
      4*(L+M) ≤ 2*((projectiveDegree P univ:ℝ)+projectiveDegree Q univ)*δ +
        2*((projectiveDegree P univ:ℝ)-projectiveDegree Q univ) *
          (projectiveMean P - projectiveMean Q +
            L/projectiveDegree P univ - M/projectiveDegree Q univ) := by
  obtain ⟨hi₁,hi₂⟩ := diagonalSeries_irreducible hp hq hi
  have h₀ := hf.curve_bound hg h hp hq hi hP hQ hd
  have h₁ : (projectiveDegree P univ:ℝ) ≠ 0 := by
    exact_mod_cast (projectiveDegree_pos P hp hi.1).ne'
  have h₂ : (projectiveDegree Q univ:ℝ) ≠ 0 := by
    exact_mod_cast (projectiveDegree_pos Q hq hi.1).ne'
  rw [projectiveVolume_formula hp hi₁,projectiveVolume_formula hq hi₂,hP,hQ,Nat.cast_one]
  linarith only [h₀,mul_div_cancel₀ L h₁,mul_div_cancel₀ M h₂]

end
end Bogomolov
