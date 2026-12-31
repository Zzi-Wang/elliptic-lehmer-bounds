import Bogomolov.GeoTanUIKernel

/-! Integration against the inverse-square derivative at small radii. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section

theorem geo_inverse_decay {a b M : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hM : 0 ≤ M) (hf : ∀ s, a ≤ s → ∃ t, HasDerivAt f t s ∧ t ≤ M / s^2) :
    f b ≤ f a + M / a := by
  let g := fun s => f s + M*s⁻¹
  have hg (s) (hs : s ∈ Ici a) : ∃ t, HasDerivAt g t s ∧ t ≤ 0 := by
    obtain ⟨t,ht,h₁⟩ := hf s hs
    refine ⟨_,ht.add ((hasDerivAt_inv (ha.trans_le hs).ne').const_mul M),?_⟩
    rwa [mul_neg,← sub_eq_add_neg,sub_nonpos,← div_eq_mul_inv]
  have hu : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun s hs => (hg s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_,ht,hu⟩ := hg s (interior_subset hs)
      rwa [ht.deriv]
  have h := hu (show a ∈ Ici a from mem_Ici.mpr le_rfl) (show b ∈ Ici a from hb) hb
  unfold g at h
  rw [div_eq_mul_inv]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hM (inv_nonneg.mpr (ha.le.trans hb)))) h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {c s L : ℝ} {K : Set E} {w : E → ℝ}

def geoRieszFactor (d : ℕ) := (1/2:ℝ) * (1/2)^d * (Real.pi^d / d.factorial)

theorem geoCenterMass_full_lower (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hi : Integrable w κ)
    (hd : ∀ᵐ z ∂κ, ∀ r : ℝ, 0 < r → planeBall d r ≤ σ.real (ball z r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, geoRieszFactor d * (∫ z, w z - ε ∂κ) ≤
      geoCenterMass κ (geoWeight σ w) d (1/2) s := by
  have _ := FiniteDimensional.proper_real E
  have _ : IsFiniteMeasureOnCompacts (geoWeight σ w) := geo_weight_finite hw
  have hL : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hw.continuousOn) (ε/2) (by positivity)
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  have hc : (1:ℝ)/2 < 1 := by norm_num
  filter_upwards [eventually_gt_atTop ((1/2)/r^2)] with s hs
  have hs₀ : 0 < s := lt_trans (by positivity) hs
  let R := Real.sqrt ((1/2)/s)
  have hR : 0 < R := by unfold R; positivity
  have he : R^2 = (1/2)/s := Real.sq_sqrt (by positivity)
  have hR' : R < r := by
    rw [← sq_lt_sq₀ hR.le hr.le,he,div_lt_iff₀ hs₀,mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hs
  have he' : s*R^2 = 1/2 := by rw [he,mul_div_cancel₀ _ hs₀.ne']
  rw [← integral_const_mul]
  refine integral_mono_ae ((hi.sub (integrable_const _)).const_mul _)
    (geoCenterMass_deriv (σ := geoWeight σ w) hK hκ hc hs₀ d).2.1 ?_
  filter_upwards [hκ,hd] with z hz hdz
  rw [geoWeight_integral hw.aestronglyMeasurable (ae_of_all _ hp)]
  by_cases h : w z ≤ ε
  · refine (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ geoRieszFactor d by
      unfold geoRieszFactor; positivity) (sub_nonpos.mpr h)).trans ?_
    exact integral_nonneg fun _ => mul_nonneg (hp _) (mul_nonneg (by positivity)
      (Real.smoothTransition.nonneg _))
  have h₀ (y : E) (hy : y ∈ ball z R) : w z / 2 ≤ w y := by
    have hr' : dist y z < min δ 1 := (mem_ball.mp hy).trans hR'
    have hh := hu y (mem_cthickening_of_dist_le _ _ _ _ hz (lt_min_iff.mp hr').2.le)
      z (self_subset_cthickening K hz) (lt_min_iff.mp hr').1
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  have h₁ := (mul_le_mul_of_nonneg_left (hdz R hR)
    (show 0 ≤ w z / 2 * s^d by have := hp z; positivity)).trans
    (geo_weighted_small_ball z hw hp hR hs₀ he'.le h₀)
  refine le_trans ?_ h₁
  rw [planeBall,pow_mul]
  apply (mul_le_mul_of_nonneg_left (sub_le_self (w z) hε.le)
    (show 0 ≤ geoRieszFactor d by unfold geoRieszFactor; positivity)).trans_eq
  unfold geoRieszFactor
  rw [show (1/2:ℝ)^d = (s*R^2)^d by rw [he']]
  ring

end
end Bogomolov