import Bogomolov.ArithRankGrowth

/-! Homogeneity of the canonical Hilbert height for positive tensor powers. -/
namespace Bogomolov
open Filter Set
noncomputable section

theorem arith_limsup_mul {u : ℕ → ℝ} (hb : IsBoundedUnder (· ≤ ·) atTop u)
    (hn : ∀ n, 0 ≤ u n) {c : ℝ} (hc : 0 < c) :
    limsup (fun n => c * u n) atTop = c * limsup u atTop := by
  have hv : IsBoundedUnder (· ≤ ·) atTop (fun n => c * u n) := by
    obtain ⟨M,hM⟩ := hb
    refine ⟨c*M,?_⟩
    exact (show ∀ᶠ n in atTop, u n ≤ M from hM).mono fun _ h =>
      mul_le_mul_of_nonneg_left h hc.le
  have hlu := isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ) (Eventually.of_forall hn)
  have hlv := isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
    (Eventually.of_forall (fun n => mul_nonneg hc.le (hn n)))
  apply le_antisymm
  · apply (limsup_le_iff hlv hv).mpr
    intro y hy
    rw [mul_comm] at hy
    filter_upwards [eventually_lt_of_limsup_lt ((lt_div_iff₀ hc).mpr hy) hb] with n h
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp h)
  · rw [mul_comm,← le_div_iff₀ hc]
    apply (limsup_le_iff hlu hb).mpr
    intro y hy
    rw [div_lt_iff₀ hc,mul_comm y] at hy
    filter_upwards [eventually_lt_of_limsup_lt hy hv] with n h
    exact lt_of_mul_lt_mul_left h hc.le

variable {I A F : Type*} [Field F] [Fintype I] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] {P : A → I → F} {S : Set A}

theorem PolarizedModel.mean_dilate (H : PolarizedModel P) (hS : IntegralProper P S)
    {q : ℕ} (hq : 0 < q) (k : ℕ) :
    limsup (fun n => arithmeticMeanSeq P S k (n*q)) atTop =
      limsup (arithmeticMeanSeq P S k) atTop := by
  let _ : TopologicalSpace A := zariski P
  have : IrreducibleSpace S := isIrreducible_iff_irreducibleSpace.mp hS.integral
  have hm := grassHeight_mono H.nonzero ((H.double_continuous k).comp
    (show Continuous (fun x : S => x.val) from continuous_subtypeVal))
  exact scaled_hilbert_dilate (v := doubledCoords P S k) (fun _ => H.nonzero _) (by positivity)
    hm ((H.iterated_bounds hS).1 k) hq

theorem PolarizedModel.mean_veronese (H : PolarizedModel P) (hS : IntegralProper P S)
    {q : ℕ} (hq : 0 < q) :
    upperHilbertMean (fun x => veronese q (P x)) S = q * upperHilbertMean P S := by
  obtain ⟨hb,hn,hl⟩ := H.iterated_bounds hS
  have hc : 0 < (q:ℝ) := by positivity
  have he (k : ℕ) :
      limsup (arithmeticMeanSeq (fun x => veronese q (P x)) S k) atTop =
      q * limsup (arithmeticMeanSeq P S k) atTop := by
    have hseq : arithmeticMeanSeq (fun x => veronese q (P x)) S k =
        fun n => (q:ℝ) * arithmeticMeanSeq P S k (n*q) := by
      funext n
      change (1/4:ℝ)^k * hilbertMean (fun x => veronese q (doubledCoords P S k x)) n =
        (q:ℝ) * ((1/4:ℝ)^k * hilbertMean (doubledCoords P S k) (n*q))
      rw [hilbertMean_veronese _ hq,mul_left_comm]
    have hb' : IsBoundedUnder (· ≤ ·) atTop (fun n => arithmeticMeanSeq P S k (n*q)) := by
      have ht : Tendsto (fun n => n*q) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hq) tendsto_id
      obtain ⟨M,hM⟩ := hb k
      refine ⟨M,?_⟩
      exact ht.eventually (show ∀ᶠ n in atTop, arithmeticMeanSeq P S k n ≤ M from hM)
    rw [hseq,arith_limsup_mul hb' (fun _ => arithmeticMeanSeq_nonneg _ _ _ _) hc,
      H.mean_dilate hS hq]
  unfold upperHilbertMean
  simp_rw [he]
  exact arith_limsup_mul hl hn hc

theorem PolarizedModel.upperHilbert_veronese (H : PolarizedModel P) (hS : IntegralProper P S)
    {q : ℕ} (hq : 0 < q) :
    upperHilbertIntersection (fun x => veronese q (P x)) S =
      (q:ℝ)^(dimension P S+1) * upperHilbertIntersection P S := by
  obtain ⟨hd,hD⟩ := projective_veronese H.nonzero hS.integral.1 hq
  rw [upperHilbertIntersection,upperHilbertIntersection,hd,hD,H.mean_veronese hS hq,pow_succ]
  push_cast
  ring

theorem PolarizedModel.upperHilbert_bound (H : PolarizedModel P) (hS : IntegralProper P S) :
    0 ≤ upperHilbertIntersection P S ∧ upperHilbertIntersection P S ≤
      ((dimension P S:ℝ)+1) * (projectiveDegree P S:ℝ) * minimumHeight P 1 S := by
  obtain ⟨hn,hu⟩ := H.fundamental_upper hS
  have := projectiveDegree_pos P H.nonzero hS.integral.1
  rw [upperHilbertIntersection]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left hu (by positivity)⟩

end
end Bogomolov
