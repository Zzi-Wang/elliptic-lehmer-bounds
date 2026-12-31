import Bogomolov.GeoTanUIPeriod

/-! Localized quantitative integral control for smooth potentials
on a compact periodic complex cycle. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem geo_cycle_absorb_bound (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) :
    ∃ N B : ℝ, 0 < N ∧ 0 ≤ B ∧
      ∀ U : Set E, MeasurableSet U → U ⊆ geoCell D e → ∀ a : ℝ, 1 ≤ a →
      ∀ w : E → ℝ, ContDiff ℝ 2 w → (∀ x, 0 ≤ w x) →
      (∀ z ∈ geoPeriods D e, ∀ x, w (z+x) = w x) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂geoCycleMeasure D e S, geoLap D e S w x ≤ M) →
      geoRieszFactor (dimension P S) * (∫ z in U, w z ∂geoCycleMeasure D e S) ≤
        (geoCycleMeasure D e S).real U * a^(dimension P S) * N *
          (∫ y in geoCell D e, w y ∂geoCycleMeasure D e S) + B*M/a := by
  let σ := geoCycleMeasure D e S
  have _ := geoCycle_finite_compacts D e hs
  have _ := FiniteDimensional.proper_real E
  let K := closure (geoCell D e)
  have hK : IsCompact K := (geoCell_bounded D e).isCompact_closure
  obtain ⟨N,hN,hwindow⟩ := geo_period_compact_bound D e S
    (show IsCompact (cthickening 1 K) from hK.cthickening)
  obtain ⟨B,hB,hgrowth⟩ := geoCycle_growth D e hs hK
  refine ⟨N,B.toReal/4*N*σ.real (geoCell D e),hN,by positivity,?_⟩
  intro U hu hsub a ha w hw hp hper M h₀ hM
  have ha' := zero_lt_one.trans_le ha
  let κ := σ.restrict U
  have _ : IsFiniteMeasure κ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (hsub.trans subset_closure)).trans_lt hK.measure_lt_top⟩
  have hκ : ∀ᵐ z ∂κ, z ∈ K := (ae_restrict_mem hu).mono fun _ h => subset_closure (hsub h)
  have hd : ∀ᵐ z ∂κ, ∀ r : ℝ, 0 < r → planeBall (dimension P S) r ≤ σ.real (ball z r) :=
    (ae_restrict_of_ae (geoCycle_mem D e hs.closed)).mono fun _ h => geo_cycle_ball_real D e he hs h
  have hb (y : E) (r : ℝ) (hr : 0 < r) : κ.real (ball y r) ≤ B.toReal*r^(2*dimension P S) := by
    have h₁ : κ (ball y r) ≤ B * ENNReal.ofReal r ^ (2*dimension P S) := by
      rw [show κ = σ.restrict U from rfl,Measure.restrict_apply measurableSet_ball]
      exact (measure_mono (inter_subset_inter_right _ (hsub.trans subset_closure))).trans
        (hgrowth y r hr)
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top hB.ne
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne) h₁
    rwa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le] at h₂
  let k := fun x => M - geoLap D e S w x
  have hk : LocallyIntegrable k σ :=
    continuous_const.locallyIntegrable.sub (geoLap_local D e hs hw)
  have hk' : 0 ≤ᵐ[σ] k := hM.mono fun _ h => sub_nonneg.mpr h
  have hki : ∫ x in geoCell D e, k x ∂σ = σ.real (geoCell D e) * M := by
    have h₁ := geo_period_stokes D e he hs (geoGradient_smooth hw)
      (fun z => geo_gradient_periodic hw hper z z.prop)
    unfold k
    rw [integral_sub (geoCell_integrable D e (S := S) continuous_const.locallyIntegrable)
      (geoCell_integrable D e (geoLap_local D e hs hw)),geoLap,h₁,sub_zero,setIntegral_const,smul_eq_mul]
  have hkw := hwindow k hk hk' (fun z hz x => by
    unfold k
    rw [geoLap_periodic D e _ hw hper _ hz])
  rw [hki] at hkw
  have hw' := hwindow w hw.continuous.locallyIntegrable (ae_of_all _ hp) hper
  have hl : ∀ᵐ x ∂σ, -k x ≤ geoTangentLap (geoCycleFrame D e S) w x := by
    filter_upwards [geoCycle_regular_ae D e hs] with x hx
    rw [geo_cycle_lap D e hw (geoRegularOpen_subset _ _ hx)]
    unfold k geoLap
    linarith
  have hi : Integrable w κ := (hw.continuous.continuousOn.integrableOn_compact
    (μ := σ) hK).mono_set (hsub.trans subset_closure)
  have ht := (geoCycle_stationary D e he hs).riesz_absorb hK hκ ha hd
    ENNReal.toReal_nonneg hb hw hp hi hk hk' hl
  rw [show κ.real univ = σ.real U from by
    rw [Measure.real_def,Measure.real_def,show κ = σ.restrict U from rfl,Measure.restrict_apply_univ]] at ht
  refine ht.trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by positivity))
      (show 0 ≤ σ.real U from measureReal_nonneg)).trans_eq (by ring)
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkw (by positivity :
      0 ≤ B.toReal/4)) ha'.le).trans_eq (by ring)

end
end Bogomolov