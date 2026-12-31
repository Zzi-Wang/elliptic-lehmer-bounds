import Bogomolov.GeoTanPLCharge

/-! Weighting the polar set by a continuous test function.
Compact inner approximation is needed only where the test is
strictly positive and the polar set itself is regular. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} {F : E → ℝ} {K Z : Set E} {b M : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem geoWeight_finite (hf : Integrable F σ) (hp : 0 ≤ᵐ[σ] F) :
    IsFiniteMeasure (geoWeight σ F) :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    hf.aestronglyMeasurable hp).mpr hf)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem geoWeight_real (hf : AEStronglyMeasurable F σ) (hp : 0 ≤ᵐ[σ] F)
    (hK : MeasurableSet K) : (geoWeight σ F).real K = ∫ x in K, F x ∂σ := by
  rw [← integral_indicator_one hK,geoWeight_integral hf hp,← integral_indicator hK]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K <;> simp [hx]

theorem geoWeight_compact_le (hf : Integrable F σ) (hF : Continuous F) (hp : ∀ y, 0 ≤ F y)
    (hz : ∀ᵐ x ∂σ, x ∈ Z) (hM : 0 ≤ M)
    (h : ∀ K : Set E, IsCompact K → K ⊆ Z → (∀ x ∈ K, 0 < F x) →
      (∫ x in K, F x ∂σ) ≤ M) : (∫ x, F x ∂σ) ≤ M := by
  let μ := geoWeight σ F
  have hp' : 0 ≤ᵐ[σ] F := ae_of_all _ hp
  have _ : IsFiniteMeasure μ := geoWeight_finite hf hp'
  have ha : ∀ᵐ x ∂μ, x ∈ Z ∧ 0 < F x := by
    apply (ae_withDensity_iff hF.measurable.ennreal_ofReal).mpr
    filter_upwards [hz] with x hx
    exact fun h => ⟨hx,lt_of_not_ge fun hx' => h (ENNReal.ofReal_eq_zero.mpr hx')⟩
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have he : μ Nᶜ = μ univ := measure_eq_measure_of_null_sdiff (subset_univ _) (by simpa)
  by_contra! ht
  have hu : ENNReal.ofReal M < μ Nᶜ := by
    rw [he,ENNReal.ofReal_lt_iff_lt_toReal hM (measure_ne_top _ _),
      ← Measure.real_def,show μ = _ from rfl,geoWeight_real hf.aestronglyMeasurable hp'
        MeasurableSet.univ,setIntegral_univ]
    exact ht
  obtain ⟨K,hK,hc,hlt⟩ := hm.compl.exists_lt_isCompact hu
  have hk (x : E) (hx : x ∈ K) : x ∈ Z ∧ 0 < F x := by
    by_contra hh
    exact hK hx (hN hh)
  have hlt' := (ENNReal.ofReal_lt_iff_lt_toReal hM (measure_ne_top _ _)).mp hlt
  rw [← Measure.real_def,show μ = _ from rfl,geoWeight_real hf.aestronglyMeasurable hp'
    hc.measurableSet] at hlt'
  exact not_lt.mpr (h K hc (fun _ hx => (hk _ hx).1) (fun _ hx => (hk _ hx).2)) hlt'

omit [MeasurableSpace E] [BorelSpace E] in
theorem geo_test_near (hf : Continuous F) (hK : IsCompact K) (hp : ∀ x ∈ K, 0 < F x)
    (hb : 1 < b) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y, dist x y < δ → F x ≤ b * F y := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  have _ := FiniteDimensional.proper_real E
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn h hf.continuousOn
  have hL : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨δ,hδ,hg⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hf.continuousOn)
    ((b-1)*F z/b) (div_pos (mul_pos (by linarith) (hp _ hz)) hb₀)
  refine ⟨min 1 δ,by positivity,fun x hx y hy => ?_⟩
  have hh := hg x (self_subset_cthickening K hx) y
    (mem_cthickening_of_dist_le _ _ _ _ hx (by rw [dist_comm]; exact (lt_min_iff.mp hy).1.le))
    (lt_min_iff.mp hy).2
  rw [Real.dist_eq,abs_lt,lt_div_iff₀ hb₀] at hh
  have hm : F z ≤ F x := hmin hx
  nlinarith

theorem geoWeight_outer_ball [IsFiniteMeasureOnCompacts σ] {d : ℕ}
    (hf : Continuous F) (h₀ : ∀ x, 0 ≤ F x)
    (hK : IsCompact K) (hp : ∀ x ∈ K, 0 < F x) (hb : 1 < b)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h : ∀ y : E, ∀ r : ℝ, 0 < r → r < r₀ →
      (σ.restrict K).real (ball y r) ≤ b * planeBall d r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ∀ r : ℝ, 0 < r → r < δ →
      (geoWeight (σ.restrict K) F).real (ball y r) ≤ b^2 * F y * planeBall d r := by
  obtain ⟨δ,hδ,hh⟩ := geo_test_near hf hK hp hb
  have _ : IsFiniteMeasure (σ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := σ)⟩
  refine ⟨min δ r₀,by positivity,fun y r hr hr' => ?_⟩
  rw [geoWeight_real hf.aestronglyMeasurable (ae_of_all _ h₀) measurableSet_ball]
  have hi := hf.continuousOn.integrableOn_compact (μ := σ) hK
  have ht : (∫ x in ball y r, F x ∂σ.restrict K) ≤
      ∫ _ in ball y r, b*F y ∂σ.restrict K := by
    refine integral_mono_ae (Integrable.mono_measure hi Measure.restrict_le_self) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_restrict_mem hK.measurableSet)] with x hx hx'
    exact hh _ hx' y ((mem_ball.mp hx).trans (lt_min_iff.mp hr').1)
  rw [setIntegral_const,smul_eq_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (h _ _ hr (lt_min_iff.mp hr').2)
    (mul_nonneg (zero_lt_one.trans hb).le (h₀ _))).trans_eq ?_)
  ring

end
end Bogomolov