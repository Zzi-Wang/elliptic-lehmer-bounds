import Bogomolov.ArithLayerCount
import Bogomolov.ArithProductSlope
import Bogomolov.ArithSeriesReplication
import Bogomolov.ArithHilbertBridge

/-! Replication applied simultaneously to all sections above an
arithmetic slope threshold. -/
namespace Bogomolov
open Module Filter Finset Real
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : X → I → F} {r C : ℕ}

theorem arith_max_linear [IsAlgClosed F] (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) Set.univ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i < powerRank P n, seriesMaximum (seriesPower P n) i ≤ n*B := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨D,S,hS,he⟩ := cone_small_samples hp hi
  let B := |D| + log (Fintype.card I)
  refine ⟨B,add_nonneg (abs_nonneg _) (log_natCast_nonneg _),fun n i hi => ?_⟩
  apply seriesMaximum_bound _ hi
  intro s hs hn
  obtain ⟨f,hf⟩ := section_linear _ hs
  have hv : ∃ z : S, f (veronese n z.val) ≠ 0 := by
    by_contra! h
    have hk : evaluationSpace (fun z : S => z.val) n ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact LinearMap.mem_ker.mpr (h z)
    rw [he] at hk
    apply hn
    funext x
    rw [hf]
    exact LinearMap.mem_ker.mp (hk (Submodule.subset_span (Set.mem_range_self x)))
  obtain ⟨z,hz⟩ := hv
  have hmem : veronese n z.val ∈ Submodule.span F (Set.range (seriesPower P n)) := by
    change veronese n z.val ∈ evaluationSpace P n
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self z)
  apply (sectionSlope_span hs hn hf hmem hz).trans
  unfold B
  rw [mul_add]
  refine add_le_add ?_ ?_
  · unfold veronese
    rw [absHeight_tensor _ (hS _ z.prop).1]
    exact mul_le_mul_of_nonneg_left ((hS _ z.prop).2.trans (le_abs_self _)) (Nat.cast_nonneg _)
  · have hlog := Real.log_le_log (Nat.cast_pos.mpr (powerRank_pos hp n))
      (Nat.cast_le.mpr (powerRank_le P n))
    rw [Nat.cast_pow,Real.log_pow] at hlog
    exact hlog

theorem series_strictLevels (P : X → I → F) {t L m : ℝ} (hm : 0 < m) :
    strictLevels (fun i => m * (seriesMaximum P i-L)) (arithRank P) t ≤
      finrank F (smallSeries P (t/m+L)) := by
  unfold strictLevels
  rw [← card_range (finrank F _)]
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rw [mem_range] at hi ⊢
  apply seriesMaximum_lt_rank P _ hi
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hm,mul_comm]
  exact h

theorem series_weakLevels (P : X → I → F) (t : ℝ) :
    finrank F (smallSeries P t) ≤ weakLevels (seriesMaximum P) (arithRank P) t := by
  unfold weakLevels
  rw [← card_range (finrank F _)]
  apply card_le_card
  intro i hi
  have h := mem_range.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (h.trans_le (smallSeries_rank_le _ _)),
    le_csSup (seriesThresholds_bdd _ _) (show t ∈ seriesThresholds P i from h)⟩

theorem replication_threshold (h : PowerReplication (linearSeries P) r C)
    {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : m*C ≤ k) (t : ℝ) :
    m^r * n * strictLevels (fun i => (m:ℝ) * (seriesMaximum (seriesPower P n) i -
      log (powerRank P n))) (powerRank P n) t ≤
    n * weakLevels (seriesMaximum (seriesPower P (m*n+k))) (powerRank P (m*n+k)) t +
      m^r * C * n^r := by
  let a := t/m + log (powerRank P n)
  let W := smallSeries (seriesPower P n) a
  have hW : W ≤ (linearSeries P)^n := by
    rw [← linearSeries_pow]
    exact smallSeries_le _ _
  have ht := smallSeries_power_product P n m k a
  rw [show (m:ℝ) * (a - log (powerRank P n)) = t by
    unfold a;rw [add_sub_cancel_right,mul_div_cancel₀ _ (by positivity)]] at ht
  have := smallSeries_finite (seriesPower P (m*n+k)) t
  apply le_trans (Nat.mul_le_mul_left _ (series_strictLevels _ (by positivity : 0 < (m:ℝ))))
  exact (h n hn n le_rfl W hW m hm k hk).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((Submodule.finrank_mono ht).trans (series_weakLevels _ _))) _)


theorem replication_degree (h : PowerReplication (linearSeries P) r C)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, ∀ i < powerRank P n, seriesMaximum (seriesPower P n) i ≤ n*B)
    {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : m*C ≤ k) :
    (m:ℝ)^(r+1) * (seriesDegree (seriesPower P n) -
      powerRank P n * log (powerRank P n) - C*(n:ℝ)^r*B) ≤
    seriesDegree (seriesPower P (m*n+k)) := by
  let x (i : ℕ) := (m:ℝ) * (seriesMaximum (seriesPower P n) i - log (powerRank P n))
  let y := seriesMaximum (seriesPower P (m*n+k))
  have hx (i : ℕ) (hi : i < powerRank P n) : x i ≤ (m:ℝ)*(n*B) :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (log_natCast_nonneg _)).trans (hb _ _ hi))
      (Nat.cast_nonneg _)
  have hy (j : ℕ) (hj : j < powerRank P (m*n+k)) : 0 ≤ y j := seriesMaximum_nonneg _ hj
  have h₁ := arith_layer_count x y (show 0 ≤ (m:ℝ)^r*n by positivity)
    (Nat.cast_nonneg n) (by positivity) hx hy
    (E := (m:ℝ)^r * C * n^r) (fun t _ => by
      unfold x y
      exact_mod_cast replication_threshold h hn hm hk t)
  unfold x at h₁
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h₁
  change (m:ℝ)^r*n*(m*(seriesDegree (seriesPower P n) -
    powerRank P n * log (powerRank P n))) ≤
      n * seriesDegree (seriesPower P (m*n+k)) + _ at h₁
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
  rw [pow_succ]
  linarith

end
end Bogomolov
