import Bogomolov.PlaceCovariance

/-! From the arithmetic covariance inequality to bounded continuous
periodic tests. All time integrals are actual integrals of evolutions. -/
namespace Bogomolov
open MeasureTheory Module Real Filter Set Topology
noncomputable section

variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]
    (M : V → TorusSample E X ι κ) (w : V → ℝ)
    {q : ι → ℝ} {g r μ R : ℝ} {f : V → E → ℝ}

theorem integrated_entry (hc : PlaceCovariance M w q g r μ)
    [DecidableEq ι] (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (hq : ∀ i, 0 < q i)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hg : 1 ≤ g) (hr : 0 ≤ r) (hrg : r ≤ g) (hm : 0 ≤ μ)
    (n : (Fintype.card ι : ℝ) = 2*g) (hR : 0 < R)
    (hf : ∀ v, Trig (M v).periods (f v)) (hb : ∀ v y, |f v y| ≤ 1) (i j : ι) :
    (∑ v, w v * ∫ s in Ioi (0:ℝ), (M v).coefficient q R (f v) i j s) ≤
      8*g^3*μ^((1:ℝ)/4)*(8/√R) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hgp : 0 < g := by linarith
  let B := 8*g^3*μ^((1:ℝ)/4)
  have hB : 0 ≤ B := by unfold B; positivity
  let u := min (q i) (q j)
  let v := max (q i) (q j)
  have hu : 0 < u := lt_min (hq i) (hq j)
  have hv : 0 < v := (hq i).trans_le (le_max_left _ _)
  have hi (l : V) : Integrable ((M l).coefficient q R (f l) i j) ν :=
    (M l).coeff_integrable hq (hf l) R i j
  have hc' := combinedEntry_integrable M w hq hf R i j
  calc
    _ ≤ ∑ l, w l * (∫ s, |(M l).coefficient q R (f l) i j s| ∂ν) := by
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans abs_integral_le_integral_abs) (hw l)
    _ = ∫ s in Ioi (0:ℝ), combinedEntry M w q R f i j s := by
      unfold combinedEntry
      rw [integral_finsetSum _ (fun l _ => (hi l).abs.const_mul (w l))]
      simp_rw [integral_const_mul]
    _ ≤ ∫ s in Ioi (0:ℝ), B * spectral u v R s := by
      apply setIntegral_mono_on hc' (Integrable.const_mul (spectral_integrable hu hv hR) B)
        measurableSet_Ioi
      intro s hs
      exact (le_abs_self _).trans (hc.entry_bound M w hw hws hq hQ hg hr hrg hm n hR hs hf hb i j)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (spectral_integral hu hv hR) hB

private theorem heat_sum_scalar (hm : 0 ≤ μ) (hR : 0 < R) :
    (2*g)*(2*g*(8*g^3*μ^((1:ℝ)/4)*(8/√R))) =
      256*g^5*(μ/R^2)^((1:ℝ)/4) := by
  have h : (R^2)^((1:ℝ)/4) = √R := by
    rw [← Real.rpow_natCast_mul hR.le,Real.sqrt_eq_rpow]
    norm_num
  rw [Real.div_rpow hm (by positivity),h]
  ring

variable [DecidableEq ι]

theorem PlaceCovariance.heat_trig (hc : PlaceCovariance M w q g r μ)
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (hq : ∀ i, 0 < q i)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hg : 1 ≤ g) (hr : 0 ≤ r) (hrg : r ≤ g) (hm : 0 ≤ μ)
    (n : (Fintype.card ι : ℝ) = 2*g) (hR : 0 < R)
    (hf : ∀ v, Trig (M v).periods (f v)) (hb : ∀ v y, |f v y| ≤ 1) :
    (∑ v, w v * (M v).gap R (f v)) ≤ 256*g^5*(μ/R^2)^((1:ℝ)/4) := by
  have he (v : V) := (M v).integrate hq (hQ v) (hf v) hR
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (i : ι) (j : ι) := integrated_entry M w hc hw hws hq hQ hg hr hrg hm n hR hf hb i j
  apply le_trans (b := ∑ _ : ι, ∑ _ : ι, 8*g^3*μ^((1:ℝ)/4)*(8/√R))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hi i j
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
    exact (heat_sum_scalar hm hR).le

theorem PlaceCovariance.heat_continuous (hc : PlaceCovariance M w q g r μ)
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (hq : ∀ i, 0 < q i)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hg : 1 ≤ g) (hr : 0 ≤ r) (hrg : r ≤ g) (hm : 0 ≤ μ)
    (n : (Fintype.card ι : ℝ) = 2*g) (hR : 0 < R)
    (hf : ∀ v, Continuous (f v))
    (hp : ∀ v, ∀ y ∈ (M v).periods, ∀ x, f v (y+x) = f v x)
    (hb : ∀ v y, |f v y| ≤ 1) :
    (∑ v, w v * (M v).gap R (f v)) ≤ 256*g^5*(μ/R^2)^((1:ℝ)/4) := by
  let D := ∑ v, w v * (M v).gap R (f v)
  have hlim : Tendsto (fun ε : ℝ => D-4*ε) (𝓝[>] 0) (𝓝 D) := by
    have h : ContinuousAt (fun ε : ℝ => D-4*ε) 0 := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi 0)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε he he'
  choose u hu hb' hd using fun v => (M v).approx_gap (hf v) (hp v) (hb v) R
    (show 0 < ε from he) he'
  apply le_trans _ (hc.heat_trig M w hw hws hq hQ hg hr hrg hm n hR hu hb')
  have ht := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    mul_le_mul_of_nonneg_left (hd v) (hw v)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hws,one_mul] at ht
  exact ht

end
end Bogomolov
