import Bogomolov.GeoTanPLTest

/-! A compactly supported Poincaré–Lelong inequality on a periodic
cycle. Neither the variety nor the codimension-one polar component
needs to be smooth along the component. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S T : Set A}
    {w k : ℝ → E → ℝ} {F : E → ℝ} {M C : ℝ}

theorem geo_cycle_pole (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (ht : IntegralProper P T)
    (hst : T ⊆ S) (hd : dimension P S = dimension P T + 1)
    (hF : Continuous F) (hf : HasCompactSupport F) (hp : ∀ y, 0 ≤ F y)
    (hw : ∀ᶠ t in atTop, ContDiff ℝ 2 (w t) ∧ (∀ x, 0 ≤ w t x) ∧
      LocallyIntegrable (k t) (geoCycleMeasure D e S) ∧ 0 ≤ᵐ[geoCycleMeasure D e S] k t ∧
      (∀ᵐ x ∂geoCycleMeasure D e S, -k t x ≤ geoTangentialDiv D e S (∇ (w t)) x) ∧
      ∀ z ∈ geoPeriodicLift D e T, ∀ x, Real.exp t * ‖x-z‖^2 ≤ 1 → t/2-C ≤ w t x)
    (hl : ∀ L : Set E, IsCompact L →
      Tendsto (fun t => (∫ x in L, w t x ∂geoCycleMeasure D e S)/t) atTop (𝓝 0))
    (hm : ∃ᶠ t in atTop,
      (∫ y, k t y * F y ∂geoCycleMeasure D e S) ≤ 2 * Real.pi * M) :
    (∫ x, F x ∂geoCycleMeasure D e T) ≤ M := by
  have _ := geoCycle_finite_compacts D e hs
  have _ := geoCycle_finite_compacts D e ht
  have _ := FiniteDimensional.proper_real E
  have hM : 0 ≤ M := by
    obtain ⟨t,h₁,_,_,_,h₂,_⟩ := (hm.and_eventually hw).exists
    exact nonneg_of_mul_nonneg_right
      ((integral_nonneg_of_ae (h₂.mono fun x hx => mul_nonneg hx (hp x))).trans h₁) (by positivity)
  refine geoWeight_compact_le (hF.integrable_of_hasCompactSupport hf) hF hp
    (Z := geoPeriodicLift D e (geoRegular P T))
    ((geoCycle_regular_ae D e ht).mono fun _ h => geoRegularOpen_subset _ _ h) hM ?_
  intro K hK hZ hpos
  have hz : K ⊆ geoPeriodicLift D e T := fun _ h => (hZ h).1
  let κ := geoWeight ((geoCycleMeasure D e T).restrict K) F
  have _ : IsFiniteMeasure κ := geoWeight_finite (hF.continuousOn.integrableOn_compact hK)
    (ae_of_all _ hp)
  have hκ : ∀ᵐ z ∂κ, z ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hK.measurableSet)
  have h₀ : κ.real univ = ∫ z in K, F z ∂geoCycleMeasure D e T := by
    rw [show κ = _ from rfl,geoWeight_real hF.aestronglyMeasurable (ae_of_all _ hp)
      MeasurableSet.univ,setIntegral_univ]
  have h₁ : ∀ z ∈ K, ∀ r : ℝ, 0 < r → planeBall (dimension P T+1) r ≤
      (geoCycleMeasure D e S).real (ball z r) := by
    rw [← hd]
    exact fun _ h => geo_cycle_ball_real D e he hs (hst (hz h))
  have h₂ : ∃ R : E → Fin (2*(dimension P T+1)) → E,
      Stationary (geoCycleMeasure D e S) R ∧
      ∀ u : E → ℝ, ContDiff ℝ 2 u →
        ∀ᵐ x ∂geoCycleMeasure D e S, geoTangentLap R u x = geoTangentialDiv D e S (∇ u) x := by
    rw [← hd]
    exact ⟨_,geoCycle_stationary D e he hs,fun _ hu =>
      (geoCycle_regular_ae D e hs).mono fun _ h => geo_cycle_lap D e hu (geoRegularOpen_subset _ _ h)⟩
  obtain ⟨R,hR,hR'⟩ := h₂
  have hlim : Tendsto (fun b : ℝ => b^2*M) (𝓝[>] 1) (𝓝 M) := by
    simpa using (show Continuous (fun b : ℝ => b^2*M) by fun_prop).continuousWithinAt
      (s := Ioi 1) (x := 1) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 1 < b at hb
  obtain ⟨r,hr,hball⟩ := geoCycle_outer_ball D e ht hK (fun _ h => hZ h) hb
  obtain ⟨δ,hδ,houter⟩ := geoWeight_outer_ball hF hp hK hpos hb hr hball
  have h₃ := hR.pole_bound (w := w) (k := k) (C := C)
    hK hκ h₁ (sq_nonneg b) hδ houter hF hf
    (hw.mono fun t ht' => by
      obtain ⟨hu,hu',hk,hk',hl',hh⟩ := ht'
      exact ⟨hu,hu',hk,hk',(hl'.and (hR' _ hu)).mono fun _ h => h.1.trans_eq h.2.symm,
        fun z h => hh z (hz h)⟩) (hl _ hK.cthickening) hm
  rw [h₀] at h₃
  exact le_of_mul_le_mul_left (h₃.trans_eq (by ring)) (by positivity : 0 < 2*Real.pi)

end
end Bogomolov