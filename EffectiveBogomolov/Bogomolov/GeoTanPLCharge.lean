import Bogomolov.GeoTanPLGrowth

/-! A logarithmic pole on a set of codimension two charges at
least 2π times its normalized area. All inequalities are valid on
stationary cycles with the Euclidean lower density bound. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section

theorem geo_growth_limit {a b c d m : ℝ} {W : ℝ → ℝ}
    (hw : Tendsto (fun t => W t / t) atTop (𝓝 0))
    (h : ∃ᶠ t in atTop, a * (t/2-c) ≤ b * W t + m * (t-d)) : a/2 ≤ m := by
  have h₁ : Tendsto (fun t : ℝ => a*(1/2-c/t)) atTop (𝓝 (a/2)) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (1:ℝ)/2)).sub
        ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)).const_mul a
  have h₂ : Tendsto (fun t => b*(W t/t)+m*(1-d/t)) atTop (𝓝 m) := by
    simpa using (hw.const_mul b).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := d)).div_atTop tendsto_id)).const_mul m)
  refine le_of_tendsto_of_tendsto_of_frequently h₁ h₂
    ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro t ⟨ht,h₀⟩
  field_simp
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {c B C M δ : ℝ} {K : Set E} {w k : ℝ → E → ℝ} {F : E → ℝ}
    {T : E → Fin (2*(d+1)) → E}

theorem Stationary.pole_bound (h : Stationary σ T)
    (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hd : ∀ z ∈ K, ∀ r : ℝ, 0 < r → planeBall (d+1) r ≤ σ.real (ball z r))
    (hB₀ : 0 ≤ B) (hδ : 0 < δ)
    (hB : ∀ y : E, ∀ r : ℝ, 0 < r → r < δ → κ.real (ball y r) ≤ B*F y*planeBall d r)
    (hF : Continuous F) (hf : HasCompactSupport F)
    (hw : ∀ᶠ t in atTop, ContDiff ℝ 2 (w t) ∧ (∀ x, 0 ≤ w t x) ∧
      LocallyIntegrable (k t) σ ∧ 0 ≤ᵐ[σ] k t ∧
      (∀ᵐ x ∂σ, -k t x ≤ geoTangentLap T (w t) x) ∧
      ∀ z ∈ K, ∀ x, Real.exp t * ‖x-z‖^2 ≤ 1 → t/2-C ≤ w t x)
    (hl : Tendsto (fun t => (∫ x in cthickening 1 K, w t x ∂σ)/t) atTop (𝓝 0))
    (hm : ∃ᶠ t in atTop, (∫ y, k t y * F y ∂σ) ≤ M) :
    2 * Real.pi * κ.real univ ≤ B*M := by
  let a := 1+1/δ^2
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha' := zero_lt_one.trans_le ha
  have hb (s : ℝ) (hs : a ≤ s) (y : E) (r : ℝ) (hr : 0 < r) (hr' : s*r^2 ≤ 1) :
      κ.real (ball y r) ≤ B*F y*planeBall d r := by
    apply hB _ _ hr
    by_contra! hne
    have h₁ := mul_le_mul hs (pow_le_pow_left₀ hδ.le hne 2) (sq_nonneg _) (ha'.le.trans hs)
    have h₂ : a*δ^2 = δ^2 + 1 := by unfold a; field_simp
    nlinarith
  have hh (c : ℝ) (hc₀ : 0 < c) (hc : c < 1) :
      2*Real.pi*κ.real univ*c^(d+1) ≤ B*M := by
    let b := B*(Real.pi^d / (d+1).factorial)/4
    have hb' : 0 ≤ b := by unfold b; positivity
    have ht : ∃ᶠ t in atTop, κ.real univ * (c^(d+1) * (Real.pi^(d+1)/(d+1).factorial)) * (t/2-C) ≤
        (κ.real univ * a^(d+1)) * (∫ x in cthickening 1 K, w t x ∂σ) +
        b*M*(t-Real.log a) := by
      refine (hm.and_eventually (hw.and ((Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop a)).and (eventually_ge_atTop (2*C))))).mono ?_
      rintro t ⟨ht,⟨htw,htp,htk,htk',htl,hth⟩,ht₀,ht₁⟩
      have h₁ := geoCenterMass_lower hK hκ hc₀ hc (Real.exp_pos t) htw.continuous htp
        (show 0 ≤ t/2-C by linarith) hth hd
      have h₂ := geoCenterMass_upper (σ := σ) hK hκ hc ha htw.continuous htp (d+1)
      have h₃ : geoCenterMass κ (geoWeight σ (w t)) (d+1) c (Real.exp t) ≤
          geoCenterMass κ (geoWeight σ (w t)) (d+1) c a +
          b*M*(Real.log (Real.exp t)-Real.log a) := by
        refine geo_log_growth ha' ht₀ ?_
        intro s hs
        have hs' := ha'.trans_le hs
        obtain ⟨l,hl',hl''⟩ := h.riesz_deriv hK hκ hc hs' (hb s hs) htw htp htk htk' htl hF hf
        exact ⟨l,hl',hl''.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht hb') hs'.le)⟩
      rw [Real.log_exp] at h₃
      linarith only [h₁,h₂,h₃]
    have h₀ := geo_growth_limit hl ht
    unfold b at h₀
    rw [pow_succ Real.pi] at h₀
    apply le_of_mul_le_mul_left _ (show 0 < Real.pi^d / ((d+1).factorial:ℝ) by positivity)
    simp only [div_eq_mul_inv] at h₀ ⊢
    linarith only [h₀]
  have ht : Tendsto (fun c : ℝ => 2*Real.pi*κ.real univ*c^(d+1)) (𝓝[<] 1)
      (𝓝 (2*Real.pi*κ.real univ)) := by
    simpa using (show Continuous (fun c : ℝ => 2*Real.pi*κ.real univ*c^(d+1))
      by fun_prop).continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    self_mem_nhdsWithin] with c hc₀ hc
  exact hh c hc₀ hc

end
end Bogomolov