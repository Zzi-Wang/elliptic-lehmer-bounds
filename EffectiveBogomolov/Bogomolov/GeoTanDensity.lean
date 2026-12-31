import Bogomolov.GeoTanAreaBall

/-! The density of normalized Hausdorff measure at an embedded
regular point is the Euclidean ball constant. No global finiteness
of the measure, or choice of equations off the chart, is needed. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {f : W → E} {Z : Set E} {L : W →ₗᵢ[ℝ] E}

theorem geo_area_density_bounds (hn : finrank ℝ W = 2*d)
    (hf : HasStrictFDerivAt f L.toContinuousLinearMap 0)
    (hm : ∀ᶠ y in 𝓝 0, f y ∈ Z)
    (hv : ∀ U ∈ 𝓝 (0:W), ∀ᶠ z in 𝓝 (f 0), z ∈ Z → z ∈ f '' U)
    {k : ℝ} (hk : 1 < k) :
    let μ := (geoArea E (2*d)).restrict Z
    let B := Real.pi^d / (d.factorial:ℝ)
    ∀ᶠ r in 𝓝[>] (0:ℝ), B / (k^(2*d))^2 ≤ μ.real (ball (f 0) r) / r^(2*d) ∧
      μ.real (ball (f 0) r) / r^(2*d) ≤ B * (k^(2*d))^2 := by
  let μ := (geoArea E (2*d)).restrict Z
  have hk0 : 0 < k := zero_lt_one.trans hk
  let c : ℝ≥0 := ⟨k,hk0.le⟩
  have hc : 1 < c := hk
  filter_upwards [self_mem_nhdsWithin,geo_area_ball hn hf hm hv hc] with r hr h
  change 0 < r at hr
  obtain ⟨lo,hi⟩ := h
  have hc' : (c:ℝ) = k := rfl
  simp only [hc'] at lo hi
  rw [geo_volume_ball hn _ (show 0 < r/k by positivity)] at lo
  rw [geo_volume_ball hn _ (show 0 < k*r by positivity)] at hi
  have hfin : μ (ball (f 0) r) ≠ ⊤ := (hi.trans_lt (by finiteness)).ne
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfin) lo
  have hu := ENNReal.toReal_mono (by finiteness) hi
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,hc',
    ENNReal.toReal_ofReal (show 0 ≤ r / k by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ k * r by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi^d / (d.factorial:ℝ) by positivity)] at hl hu
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hl
  rw [mul_pow] at hu
  rw [Measure.real_def,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  change (Real.pi^d / (d.factorial:ℝ)) * r^(2*d) ≤ _ ∧ _ ≤ _
  constructor
  · rw [mul_comm]
    exact hl.trans_eq (by change k^(2*d) * _ * k^(2*d) = _; ring)
  · exact hu.trans_eq (by change k^(2*d) * (k^(2*d) * r^(2*d) * _) = _; ring)

theorem geo_area_density (hn : finrank ℝ W = 2*d)
    (hf : HasStrictFDerivAt f L.toContinuousLinearMap 0)
    (hm : ∀ᶠ y in 𝓝 0, f y ∈ Z)
    (hv : ∀ U ∈ 𝓝 (0:W), ∀ᶠ z in 𝓝 (f 0), z ∈ Z → z ∈ f '' U) :
    RegularDensity ((geoArea E (2*d)).restrict Z) d (f 0) := by
  let B := Real.pi^d / (d.factorial:ℝ)
  have hl : Tendsto (fun k : ℝ => B/(k^(2*d))^2) (𝓝[>] 1) (𝓝 B) := by
    have h : ContinuousAt (fun k : ℝ => B/(k^(2*d))^2) 1 := by fun_prop (disch := positivity)
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi 1)
  have hu : Tendsto (fun k : ℝ => B*(k^(2*d))^2) (𝓝[>] 1) (𝓝 B) := by
    have h : ContinuousAt (fun k : ℝ => B*(k^(2*d))^2) 1 := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi 1)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨k,hk,hk'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1)).and
      (hl.eventually (Ioi_mem_nhds hb))).exists
    exact (geo_area_density_bounds hn hf hm hv (show 1 < k from hk)).mono
      fun _ h => lt_of_lt_of_le hk' h.1
  · intro b hb
    obtain ⟨k,hk,hk'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1)).and
      (hu.eventually (Iio_mem_nhds hb))).exists
    exact (geo_area_density_bounds hn hf hm hv (show 1 < k from hk)).mono
      fun _ h => lt_of_le_of_lt h.2 hk'

end
end Bogomolov