import Bogomolov.GeoTanAreaIntegral

/-! Two-sided volume bounds at an embedded point of arbitrary
codimension, including zero-dimensional subvarieties. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    {d : ℕ} {f : W → E} {Z : Set E} {L : W →ₗᵢ[ℝ] E}

theorem geo_chart_metric (hf : HasStrictFDerivAt f L.toContinuousLinearMap 0)
    {k : ℝ≥0} (hk : 1 < k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ ball (0:W) ε, ∀ z ∈ ball (0:W) ε,
      dist (f y) (f z) ≤ k * dist y z ∧ dist y z ≤ k * dist (f y) (f z) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    (geo_distortion hf L.injective hk)
  refine ⟨r,hr,fun y hy z hz => ?_⟩
  have h := he (y := (y,z)) (by rw [Prod.dist_eq]; exact max_lt hy hz)
  simp only [LinearIsometry.coe_toContinuousLinearMap,L.isometry.dist_eq] at h
  exact h

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]

theorem geo_volume_ball (hn : finrank ℝ W = 2*d) (x : W) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal r ^ (2*d) * ENNReal.ofReal (Real.pi^d / d.factorial) := by
  rcases subsingleton_or_nontrivial W with h|h
  · let b := stdOrthonormalBasis ℝ W
    have h₁ : ball x r = univ := Set.Nonempty.eq_univ ⟨x,mem_ball_self hr⟩
    have h₂ : parallelepiped ℝ b = univ := Set.Nonempty.eq_univ ⟨_,zero_mem_parallelepiped _⟩
    have hd : d = 0 := by rw [finrank_zero_of_subsingleton] at hn; omega
    rw [h₁,← h₂,b.volume_parallelepiped,hd]
    simp
  · rw [InnerProductSpace.volume_ball_of_dim_even hn,hn]

theorem geo_area_ball (hn : finrank ℝ W = 2*d)
    (hf : HasStrictFDerivAt f L.toContinuousLinearMap 0)
    (hm : ∀ᶠ y in 𝓝 0, f y ∈ Z)
    (hv : ∀ U ∈ 𝓝 (0:W), ∀ᶠ z in 𝓝 (f 0), z ∈ Z → z ∈ f '' U)
    {k : ℝ≥0} (hk : 1 < k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (ball (0:W) (r/k)) ≤
        (k:ℝ≥0∞)^(2*d) * (geoArea E (2*d)).restrict Z (ball (f 0) r) ∧
      (geoArea E (2*d)).restrict Z (ball (f 0) r) ≤
        (k:ℝ≥0∞)^(2*d) * volume (ball (0:W) (k*r)) := by
  have hk1 : 1 < (k:ℝ) := hk
  have hk0 := zero_lt_one.trans hk1
  obtain ⟨ε,hε,hc⟩ := geo_chart_metric hf hk
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨a,ha,hcov⟩ := Metric.eventually_nhds_iff.mp (hv _ (ball_mem_nhds _ hε))
  have ht : Tendsto (fun r : ℝ => k * r) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun r : ℝ => k * r) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc'.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Iio_mem_nhds hε),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with r hr hrε hrδ hra
  change 0 < r at hr
  change (k:ℝ) * r < ε at hrε
  have hr₁ : r/k ≤ r := div_le_self hr.le hk1.le
  have hr₂ : r < ε := (lt_mul_of_one_lt_left hr hk1).trans hrε
  have hsmall : ball (0:W) (r/k) ⊆ ball 0 ε := ball_subset_ball (hr₁.trans hr₂.le)
  have hlarge : ball (0:W) (k*r) ⊆ ball 0 ε := ball_subset_ball hrε.le
  have hzero : (0:W) ∈ ball 0 ε := mem_ball_self hε
  have h₁ : f '' ball 0 (r/k) ⊆ ball (f 0) r ∩ Z := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' := (hc y (hsmall hy) 0 hzero).1
    refine ⟨hy'.trans_lt ?_,hsub ((mem_ball.mp hy).trans_le (hr₁.trans (le_of_lt hrδ)))⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hk0).mp hy
  have h₂ : ball (f 0) r ∩ Z ⊆ f '' ball 0 (k*r) := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨y,hy,rfl⟩ := hcov ((mem_ball.mp hz).trans hra) hz'
    exact ⟨y,(hc y hy 0 hzero).2.trans_lt (mul_lt_mul_of_pos_left hz hk0),rfl⟩
  rw [Measure.restrict_apply measurableSet_ball]
  constructor
  · have h := geoArea_compare (f := id) (g := f) (s := ball (0:W) (r/k))
      (fun y hy z hz => (hc y (hsmall hy) z (hsmall hz)).2) (2*d)
    rw [image_id,geoArea_volume hn] at h
    exact h.trans (mul_le_mul_right (measure_mono h₁) _)
  · have h := geoArea_compare (f := f) (g := id) (s := ball (0:W) (k*r))
      (fun y hy z hz => (hc y (hlarge hy) z (hlarge hz)).1) (2*d)
    rw [image_id,geoArea_volume hn] at h
    exact (measure_mono h₂).trans h

end
end Bogomolov
