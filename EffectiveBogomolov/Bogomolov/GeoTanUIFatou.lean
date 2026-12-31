import Bogomolov.GeoTanUIBound

/-! Fatou bounds for a regularized potential and vanishing in
measure of eventually empty exceptional sets. -/
namespace Bogomolov
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E] {σ : Measure E} {f : E → ℝ}
    {F : ℝ → E → ℝ} {C : ℝ}

theorem geo_fatou_bound (hf : AEStronglyMeasurable f σ) (hc : 0 ≤ C)
    (hi : ∀ t, Integrable (F t) σ)
    (ht : ∀ᵐ x ∂σ, Tendsto (fun t => F t x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ t in atTop, (∫ x, ‖F t x‖ ∂σ) ≤ C) :
    Integrable f σ ∧ (∫ x, ‖f x‖ ∂σ) ≤ C := by
  have h₁ := lintegral_liminf_le' (μ := σ) (u := atTop)
    (f := fun t x => ‖F t x‖ₑ) fun t => (hi t).aestronglyMeasurable.eNorm
  have h₂ : (∫⁻ x, ‖f x‖ₑ ∂σ) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono_ae (ht.mono fun x hx => hx.eNorm.liminf_eq.symm.le)).trans
      (h₁.trans (liminf_le_of_le (h := ?_)))
    intro B h
    obtain ⟨t,ht',hb'⟩ := (h.and hb).exists
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)] at ht'
    exact ht'.trans (ENNReal.ofReal_le_ofReal hb')
  have h : Integrable f σ := ⟨hf,hasFiniteIntegral_iff_eNorm.mpr (h₂.trans_lt
    ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm h,ENNReal.ofReal_le_ofReal_iff hc] at h₂
  exact ⟨h,h₂⟩

theorem geo_bad_measure [IsFiniteMeasure σ] {U : ℕ → Set E}
    (hm : ∀ n, MeasurableSet (U n)) (h : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, x ∉ U n) :
    Tendsto (fun n => σ.real (U n)) atTop (𝓝 0) := by
  let f := fun n => (U n).indicator (1 : E → ℝ)
  have ht : Tendsto (fun n => ∫ x, f n x ∂σ) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => (measurable_const.indicator (hm _)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) (integrable_const _) ?_
    · by_cases hx : x ∈ U n <;> simp [f,hx]
    · exact h.mono fun x hx => tendsto_const_nhds.congr'
        (hx.mono fun _ hn => (indicator_of_notMem hn _).symm)
  simpa only [f,integral_indicator_one (hm _),integral_zero] using ht

end
end Bogomolov