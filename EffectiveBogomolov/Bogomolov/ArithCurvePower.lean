import Bogomolov.ArithCurveFamily

/-! Homogeneity of the arithmetic volume under Veronese powers,
including the normalization of the mixed product on the diagonal. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F}

theorem curve_power_series (h : CurveSeries P) (hp : ∀ x, P x ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    CurveSeries (seriesPower P d) ∧
      projectiveDegree (seriesPower P d) univ = d * projectiveDegree P univ := by
  have he := projective_veronese hp h.integral.1 hd
  refine ⟨⟨seriesPower_irreducible h.integral d,he.1.trans h.dim⟩,?_⟩
  have hD := he.2
  rw [h.dim,pow_one] at hD
  exact hD

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem arith_average_reindex [Nonempty X] (e : J ≃ I) (he : ∀ x j, Q x j = P x (e j))
    (hq : ∀ x, Q x ≠ 0) :
    averageSlope Q ≤ averageSlope P + Real.log (arithRank Q) := by
  have ht : ProjectiveExpansion Q P (1 : J × Unit → F) (fun j _ => e j) := by
    intro x j
    simp [he]
  have hr : arithRank Q = arithRank P := by
    rw [← linearSeries_rank,← linearSeries_rank,series_reindex_eq e he]
  have h := ht.average (ht.coeff_ne hq) (arithRank_pos hq) hr
  simpa only [arith_unit_height,Fintype.card_unit,Nat.cast_one,mul_one,zero_add] using h

variable [IsAlgClosed F]

theorem curveSlope_power (h : CurveSeries P) (hp : ∀ x, P x ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    curveSlope (seriesPower P d) = d * curveSlope P := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr h.integral.1
  have h₁ := (curve_power_series h hp hd).1
  have hv (x : X) : seriesPower P d x ≠ 0 := veronese_ne d (hp x)
  have ha := curveSlope_tendsto hv h₁.integral h₁.dim
  have hb := arith_dilation_limit (curveSlope_tendsto hp h.integral h.dim) hd
  apply le_antisymm
  · have h' := hb.add (powerRank_log_limit hv h₁.dim)
    rw [add_zero] at h'
    apply le_of_tendsto_of_tendsto ha h'
    filter_upwards with n
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (arith_average_reindex (flattenMonomial I n d) (seriesPower_flatten P d n)
        (fun x => veronese_ne n (hv x))) (Nat.cast_nonneg _)
  · have h' := ha.add (arith_dilation_limit (powerRank_log_limit hp h.dim) hd)
    rw [mul_zero,add_zero] at h'
    apply le_of_tendsto_of_tendsto hb h'
    filter_upwards with n
    rw [← add_div]
    have he (x : X) (i : Fin (n*d) → I) :
        seriesPower P (n*d) x i =
          seriesPower (seriesPower P d) n x ((flattenMonomial I n d).symm i) := by
      rw [seriesPower_flatten,Equiv.apply_symm_apply]
    exact div_le_div_of_nonneg_right (arith_average_reindex (flattenMonomial I n d).symm
      he (fun x => veronese_ne _ (hp x))) (Nat.cast_nonneg _)

theorem curveVolume_power (h : CurveSeries P) (hp : ∀ x, P x ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    curveVolume (seriesPower P d) = (d:ℝ)^2 * curveVolume P := by
  rw [curveVolume,curveVolume,(curve_power_series h hp hd).2,curveSlope_power h hp hd]
  push_cast
  ring


omit [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem seriesPower_two_swap (P : X → I → F) (x : X) (i : I × I) :
    diagonalSeries P P x i = seriesPower P 2 x ((finTwoArrowEquiv I).symm i) := by
  rw [seriesPower,veronese,Fin.prod_univ_two]
  rfl

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem CurveSeries.diagonal (h : CurveSeries P) (hp : ∀ x, P x ≠ 0) :
    CurveSeries (diagonalSeries P P) := by
  have hp' (x : X) : seriesPower P 2 x ≠ 0 := veronese_ne 2 (hp x)
  exact ((curve_power_series h hp (show 0 < 2 by decide)).1.reindex
    (finTwoArrowEquiv I).symm (seriesPower_two_swap P) hp').1

theorem curveVolume_diagonal (h : CurveSeries P) (hp : ∀ x, P x ≠ 0) :
    curveVolume (diagonalSeries P P) = 4 * curveVolume P := by
  have hp' (x : X) : seriesPower P 2 x ≠ 0 := veronese_ne 2 (hp x)
  rw [(curve_power_series h hp (show 0 < 2 by decide)).1.volume_reindex
    (finTwoArrowEquiv I).symm (seriesPower_two_swap P) hp',
    curveVolume_power h hp (show 0 < 2 by decide)]
  norm_num

end
end Bogomolov
