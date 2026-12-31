import Bogomolov.GeoTanAreaLinear

/-! At an immersion point the image metric and the metric of the
tangent linear map have distortion arbitrarily close to one. The
Jacobian has the same local comparison. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    {x : W} {f : W → E} {L : W →L[ℝ] E} {k : ℝ≥0}

theorem geo_distortion (hf : HasStrictFDerivAt f L x) (hi : Function.Injective L)
    (hk : 1 < k) :
    ∀ᶠ z in 𝓝 (x,x),
      dist (f z.1) (f z.2) ≤ k * dist (L z.1) (L z.2) ∧
      dist (L z.1) (L z.2) ≤ k * dist (f z.1) (f z.2) := by
  obtain ⟨c,hc,hc'⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hc0 : 0 < (c:ℝ) := hc
  have hk1 : 1 < (k:ℝ) := hk
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans hk1
  let r := min ((k:ℝ)-1) (1-1/(k:ℝ))
  have hr : 0 < r := lt_min (sub_pos.mpr hk1) (sub_pos.mpr
    ((div_lt_iff₀ hk0).mpr (by simpa using hk1)))
  filter_upwards [hf.isLittleO.bound (div_pos hr hc0)] with z hz
  have hm : ‖z.1-z.2‖ ≤ c * ‖L z.1 - L z.2‖ := by
    rw [← map_sub]
    exact hc'.le_mul_norm (map_zero _) _
  rw [map_sub] at hz
  have h : |dist (f z.1) (f z.2) - dist (L z.1) (L z.2)| ≤ r * dist (L z.1) (L z.2) := by
    rw [dist_eq_norm,dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans (hz.trans ?_)
    refine (mul_le_mul_of_nonneg_left hm (div_pos hr hc0).le).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hc0.ne']
  have ha := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
  have hb := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
  constructor
  · linarith [(abs_le.mp ha).2]
  · rw [mul_comm (k:ℝ),← div_le_iff₀ hk0]
    rw [div_eq_mul_one_div,mul_comm]
    linarith [(abs_le.mp hb).1]

theorem geo_areaFactor_continuousAt (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (areaFactor f) x :=
  geoJacobian_continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)

theorem geo_areaFactor_near (hf : ContDiffAt ℝ 1 f x)
    (hi : Function.Injective (fderiv ℝ f x)) (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, areaFactor f x ≤ k * areaFactor f y ∧ areaFactor f y ≤ k * areaFactor f x := by
  have hp : 0 < areaFactor f x := geoJacobian_pos hi
  have h : areaFactor f x < k * areaFactor f x := lt_mul_of_one_lt_left hp hk
  have hc := geo_areaFactor_continuousAt hf
  have h₁ : ∀ᶠ y in 𝓝 x, areaFactor f x < k * areaFactor f y :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hc) h
  have h₂ : ∀ᶠ y in 𝓝 x, areaFactor f y < k * areaFactor f x :=
    hc.eventually_lt continuousAt_const h
  exact (h₁.and h₂).mono fun _ h => ⟨h.1.le,h.2.le⟩

theorem geoArea_local_compare {n : ℕ} (hn : finrank ℝ W = n)
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    (hf : ContDiffAt ℝ 1 f x) (hi : Function.Injective (fderiv ℝ f x)) (hk : 1 < k) :
    ∃ U ∈ 𝓝 x, ∀ s ⊆ U, MeasurableSet s →
      geoArea E n (f '' s) ≤ (k:ℝ≥0∞)^(n+1) *
        (∫⁻ y in s, ENNReal.ofReal (areaFactor f y) ∂volume) ∧
      (∫⁻ y in s, ENNReal.ofReal (areaFactor f y) ∂volume) ≤
        (k:ℝ≥0∞)^(n+1) * geoArea E n (f '' s) := by
  let L := fderiv ℝ f x
  have he := geo_distortion (hf.hasStrictFDerivAt
    (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero) hi hk
  rw [nhds_prod_eq,Filter.eventually_iff] at he
  obtain ⟨V,hV,V',hV',hpair⟩ := Filter.mem_prod_iff.mp he
  have hJ := geo_areaFactor_near hf hi hk
  refine ⟨_,inter_mem (inter_mem hV hV') hJ,fun s hs hm => ?_⟩
  let J := fun y => ENNReal.ofReal (areaFactor f y)
  have h₁ : geoArea E n (f '' s) ≤ (k:ℝ≥0∞)^n * geoArea E n (L '' s) :=
    geoArea_compare (fun y hy z hz => (hpair (show (y,z) ∈ V ×ˢ V' from
      ⟨(hs hy).1.1,(hs hz).1.2⟩)).1) _
  have h₂ : geoArea E n (L '' s) ≤ (k:ℝ≥0∞)^n * geoArea E n (f '' s) :=
    geoArea_compare (fun y hy z hz => (hpair (show (y,z) ∈ V ×ˢ V' from
      ⟨(hs hy).1.1,(hs hz).1.2⟩)).2) _
  have h₃ : geoArea E n (L '' s) = ∫⁻ _ in s, J x ∂volume := by
    rw [geoArea_linear hn hi,setLIntegral_const]
    rfl
  have hh (a b : W) (h : areaFactor f a ≤ k * areaFactor f b) : J a ≤ (k:ℝ≥0∞) * J b := by
    have hu := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_coe_nnreal] at hu
    exact hu
  constructor
  · refine h₁.trans ?_
    rw [h₃,pow_succ,mul_assoc,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul_right (setLIntegral_mono' hm (fun y hy => hh x y (hs hy).2.1)) _
  · rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_right h₂ (k:ℝ≥0∞))
    rw [h₃,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' hm (fun y hy => hh y x (hs hy).2.2)

end
end Bogomolov
