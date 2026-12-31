import Bogomolov.GeoTanUIAbsorb

/-! Quantitative uniform integrability on stationary cycles, with
no lower bound on the injectivity radius of the regular locus. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {a B : ℝ} {K : Set E} {w k : E → ℝ} {T : E → Fin (2*d) → E}

theorem Stationary.riesz_absorb (h : Stationary σ T)
    (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K) (ha : 1 ≤ a)
    (hd : ∀ᵐ z ∂κ, ∀ r : ℝ, 0 < r → planeBall d r ≤ σ.real (ball z r))
    (hB₀ : 0 ≤ B) (hB : ∀ y : E, ∀ r : ℝ, 0 < r → κ.real (ball y r) ≤ B*r^(2*d))
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x) (hi : Integrable w κ)
    (hk : LocallyIntegrable k σ) (hk' : 0 ≤ᵐ[σ] k)
    (hl : ∀ᵐ x ∂σ, -k x ≤ geoTangentLap T w x) :
    geoRieszFactor d * (∫ z, w z ∂κ) ≤
      κ.real univ * (a^d * ∫ y in cthickening 1 K, w y ∂σ) +
      B/4 * (∫ y in cthickening 1 K, k y ∂σ) / a := by
  have hc : (1:ℝ)/2 < 1 := by norm_num
  have ht : Tendsto (fun ε : ℝ => geoRieszFactor d * ((∫ z, w z ∂κ) - κ.real univ * ε))
      (𝓝[>] 0) (𝓝 (geoRieszFactor d * (∫ z, w z ∂κ))) := by
    simpa using (show Continuous (fun ε : ℝ => geoRieszFactor d *
      ((∫ z, w z ∂κ)-κ.real univ*ε)) by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)
      |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (geoCenterMass_full_lower hK hκ hw.continuous hp hi hd (show 0 < ε from hε))).exists
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul] at hb'
  have h₁ := geoCenterMass_upper (σ := σ) hK hκ hc ha hw.continuous hp d
  have hM : 0 ≤ B/4 * ∫ y in cthickening 1 K, k y ∂σ :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_restrict_of_ae hk'))
  have h₂ := geo_inverse_decay (f := geoCenterMass κ (geoWeight σ w) d (1/2))
    (zero_lt_one.trans_le ha) hb hM
    (fun _ hs => h.riesz_decay hK hκ (ha.trans hs) hB hw hp hk hk' hl)
  exact hb'.trans (h₂.trans (add_le_add_left h₁ _))

end
end Bogomolov