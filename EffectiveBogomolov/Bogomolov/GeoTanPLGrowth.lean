import Bogomolov.GeoTanPLAveraged

/-! Comparing the two ends of the logarithmic scale interval.
The large-scale estimate uses only a compact set, while the small-
scale estimate follows from vanishing along the centres. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section

theorem geo_log_growth {a b M : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hf : ∀ s, a ≤ s → ∃ t, HasDerivAt f t s ∧ t ≤ M / s) :
    f b ≤ f a + M * (Real.log b - Real.log a) := by
  let g := fun s => f s - M*Real.log s
  have hg (s) (hs : s ∈ Ici a) : ∃ t, HasDerivAt g t s ∧ t ≤ 0 := by
    obtain ⟨t,ht,h₁⟩ := hf s hs
    refine ⟨_,ht.sub ((Real.hasDerivAt_log (ha.trans_le hs).ne').const_mul M),?_⟩
    rwa [sub_nonpos,← div_eq_mul_inv]
  have hu : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun s hs => (hg s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_,ht,hu⟩ := hg s (interior_subset hs)
      rwa [ht.deriv]
  have h := hu (show a ∈ Ici a from mem_Ici.mpr le_rfl) (show b ∈ Ici a from hb) hb
  unfold g at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {c s L : ℝ} {K : Set E} {w : E → ℝ}

theorem geoCenterMass_upper (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc : c < 1) (hs : 1 ≤ s) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (d : ℕ) :
    geoCenterMass κ (geoWeight σ w) d c s ≤
      κ.real univ * (s^d * ∫ y in cthickening 1 K, w y ∂σ) := by
  have _ := FiniteDimensional.proper_real E
  have _ : IsFiniteMeasureOnCompacts (geoWeight σ w) := geo_weight_finite hw
  have hs' := zero_lt_one.trans_le hs
  have h₁ := (geoCenterMass_deriv (σ := geoWeight σ w) hK hκ hc hs' d).2.1
  have ht : IsCompact (cthickening 1 K) := hK.cthickening
  rw [← smul_eq_mul,← integral_const]
  refine integral_mono_ae h₁ (integrable_const _) ?_
  filter_upwards [hκ] with z hz
  rw [geoWeight_integral hw.aestronglyMeasurable (ae_of_all _ hp),
    ← integral_indicator ht.measurableSet,← integral_const_mul]
  refine integral_mono (geo_weighted_radial_deriv z hc hs' hw hp d).2.1
    (((integrable_indicator_iff ht.measurableSet).mpr
      (hw.continuousOn.integrableOn_compact ht)).const_mul _) ?_
  intro y
  dsimp only
  by_cases hy : y ∈ cthickening 1 K
  · rw [indicator_of_mem hy,radial,mul_comm _ (w y)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.smoothTransition.le_one _)) (hp y)
  · have hn : 1 < ‖y-z‖ := by
      rw [← dist_eq_norm]
      exact not_le.mp fun h => hy (mem_cthickening_of_dist_le y z _ _ hz h)
    rw [indicator_of_notMem hy,radial,cutoff_zero hc (one_le_mul_of_one_le_of_one_le hs
      (one_le_pow₀ hn.le))]
    simp

theorem geoCenterMass_lower (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc₀ : 0 < c) (hc : c < 1) (hs : 0 < s) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hl : 0 ≤ L) (h : ∀ z ∈ K, ∀ x, s*‖x-z‖^2 ≤ 1 → L ≤ w x)
    (hd : ∀ z ∈ K, ∀ r : ℝ, 0 < r → planeBall d r ≤ σ.real (ball z r)) :
    κ.real univ * (L * c^d * (Real.pi^d / d.factorial)) ≤
      geoCenterMass κ (geoWeight σ w) d c s := by
  have _ : IsFiniteMeasureOnCompacts (geoWeight σ w) := geo_weight_finite hw
  have h₁ := (geoCenterMass_deriv (σ := geoWeight σ w) hK hκ hc hs d).2.1
  let r := Real.sqrt (c/s)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 = c/s := Real.sq_sqrt (by positivity)
  have he : s*r^2 = c := by rw [hr',mul_div_cancel₀ _ hs.ne']
  rw [← smul_eq_mul,← integral_const]
  refine integral_mono_ae (integrable_const _) h₁ ?_
  filter_upwards [hκ] with z hz
  rw [geoWeight_integral hw.aestronglyMeasurable (ae_of_all _ hp)]
  have hl' : L * c^d * (Real.pi^d / d.factorial) = L * s^d * planeBall d r := by
    rw [planeBall,pow_mul,← he]
    ring
  rw [hl']
  refine (mul_le_mul_of_nonneg_left (hd z hz r hr) (by positivity : 0 ≤ L*s^d)).trans ?_
  rw [mul_comm _ (σ.real _),← smul_eq_mul,← integral_indicator_const _ measurableSet_ball]
  refine integral_mono ((integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_ne_top)) (geo_weighted_radial_deriv z hc hs hw hp d).2.1 ?_
  intro y
  dsimp only
  by_cases hy : y ∈ ball z r
  · have hle : s*‖y-z‖^2 ≤ c := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le : ‖y-z‖ ≤ r) 2) hs.le).trans_eq he
    rw [indicator_of_mem hy,radial,cutoff_one hc hle,mul_one]
    exact mul_le_mul_of_nonneg_right (h z hz y (hle.trans hc.le)) (by positivity)
  · rw [indicator_of_notMem hy,radial]
    exact mul_nonneg (hp _) (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))

end
end Bogomolov