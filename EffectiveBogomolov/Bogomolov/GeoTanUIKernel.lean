import Bogomolov.GeoTanPLLimit

/-! Averaging the Riesz inequality against a measure of the same
dimension gives an integrable error in the inverse squared scale. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {s B : ℝ} {K : Set E} {w k : E → ℝ}
    {T : E → Fin (2*d) → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem geoPrimitive_outer (hκ : ∀ᵐ z ∂κ, z ∈ K) (hs : 1 ≤ s)
    (hB : ∀ y : E, ∀ r : ℝ, 0 < r → κ.real (ball y r) ≤ B*r^(2*d)) (y : E) :
    (∫ z, geoRadialPrimitive z (1/2) s y ∂κ) ≤
      (cthickening 1 K).indicator (fun _ => B/s^d) y := by
  have hs₀ := zero_lt_one.trans_le hs
  have hc : (1:ℝ)/2 < 1 := by norm_num
  let r := Real.sqrt (1/s)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = 1/s := Real.sq_sqrt (by positivity)
  have hr' : r ≤ 1 := by
    have : r^2 ≤ 1 := he.trans_le (div_le_self zero_le_one hs)
    nlinarith
  have hz (z : E) (hz : z ∉ ball y r) : geoRadialPrimitive z (1/2) s y = 0 := by
    apply geoPrimitive_zero hc
    have ht : r ≤ ‖y-z‖ := by rwa [mem_ball,dist_comm,dist_eq_norm,not_lt] at hz
    rw [mul_comm,← div_le_iff₀ hs₀,← he]
    exact pow_le_pow_left₀ hr.le ht 2
  by_cases hy : y ∈ cthickening 1 K
  · rw [indicator_of_mem hy]
    have h : (∫ z, geoRadialPrimitive z (1/2) s y ∂κ) ≤ κ.real (ball y r) := by
      rw [← integral_indicator_one measurableSet_ball]
      apply integral_mono_of_nonneg _ ((integrable_const _).indicator measurableSet_ball)
      · exact ae_of_all _ fun z => by
          by_cases h : z ∈ ball y r
          · rw [indicator_of_mem h]
            exact (geoPrimitive_bounds hc (mul_nonneg hs₀.le (sq_nonneg _))).2.trans
              (Real.smoothTransition.le_one _)
          · rw [indicator_of_notMem h]
            exact (hz z h).le
      · exact ae_of_all _ fun _ => (geoPrimitive_bounds hc
          (mul_nonneg hs₀.le (sq_nonneg _))).1
    exact h.trans ((hB _ _ hr).trans_eq (by rw [pow_mul,he,div_pow,one_pow,mul_one_div]))
  · rw [indicator_of_notMem hy]
    refine le_of_eq (integral_eq_zero_of_ae (hκ.mono fun z h => hz _ ?_))
    exact fun h' => hy (mem_cthickening_of_dist_le y z _ _ h
      (by rw [dist_comm]; exact (mem_ball.mp h').le.trans hr'))

theorem Stationary.riesz_decay (h : Stationary σ T)
    (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K) (hs : 1 ≤ s)
    (hB : ∀ y : E, ∀ r : ℝ, 0 < r → κ.real (ball y r) ≤ B*r^(2*d))
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hk : LocallyIntegrable k σ) (hk' : 0 ≤ᵐ[σ] k)
    (hl : ∀ᵐ x ∂σ, -k x ≤ geoTangentLap T w x) :
    ∃ a, HasDerivAt (geoCenterMass κ (geoWeight σ w) d (1/2)) a s ∧
      a ≤ B/4 * (∫ y in cthickening 1 K, k y ∂σ) / s^2 := by
  have _ := FiniteDimensional.proper_real E
  have _ : IsFiniteMeasureOnCompacts (geoWeight σ w) := geo_weight_finite hw.continuous
  have _ := geoWeight_locally_finite hk hk'
  have hc : (1:ℝ)/2 < 1 := by norm_num
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ := geoCenterMass_deriv (σ := geoWeight σ w) hK hκ hc hs₀ d
  have h₂ := geoPrimitive_average (σ := geoWeight σ k) hK hκ hc hs₀
  refine ⟨_,h₁.2.2,?_⟩
  have hi := integral_mono h₁.1 (h₂.1.const_mul (s^d/(4*s^2)))
    (fun z => h.riesz_rate z hc hs₀ hw hp hk hk' hl)
  rw [integral_const_mul,h₂.2] at hi
  have ht : IsCompact (cthickening 1 K) := hK.cthickening
  have hh := integral_mono_of_nonneg (μ := geoWeight σ k)
    (f := fun y => ∫ z, geoRadialPrimitive z (1/2) s y ∂κ)
    (ae_of_all _ fun _ => integral_nonneg fun _ => (geoPrimitive_bounds hc
      (mul_nonneg hs₀.le (sq_nonneg _))).1)
    ((integrable_indicator_iff ht.measurableSet).mpr
      (integrableOn_const ht.measure_lt_top.ne))
    (ae_of_all _ (geoPrimitive_outer hκ hs hB))
  rw [integral_indicator_const _ ht.measurableSet,geoWeight_real hk.aestronglyMeasurable hk'
    ht.measurableSet,smul_eq_mul] at hh
  refine hi.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  field_simp

end
end Bogomolov