import Bogomolov.GeoTanPLCycle

/-! Periodic Poincaré–Lelong inequality. Periodization is performed
after applying the local inequality, so no assumptions on the cell
boundary relative to either of the two cycles are required. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S T : Set A}
    {w k : ℝ → E → ℝ} {F b : E → ℝ} {M C : ℝ}

theorem geo_period_cut_integral (S : Set A) (hb : Continuous b) (hc : HasCompactSupport b)
    (h₁ : ∀ x, geoPeriodize (geoPeriods D e) b x = 1)
    (hF : LocallyIntegrable F (geoCycleMeasure D e S))
    (hp : ∀ g ∈ geoPeriods D e, ∀ x, F (g+x) = F x) :
    (∫ x, b x * F x ∂geoCycleMeasure D e S) =
      ∫ x in geoCell D e, F x ∂geoCycleMeasure D e S := by
  have _ := geoPeriods_discrete D e
  have _ := geoPeriods_countable D e
  have _ := geoCycle_periodic D e S
  obtain ⟨t,ht⟩ := geo_period_finite (geoPeriods D e) (geoCell_bounded D e) hc
  let f := fun x => b x * F x
  have hi : Integrable f (geoCycleMeasure D e S) :=
    hF.integrable_smul_left_of_hasCompactSupport hb hc
  have hz (g : geoPeriods D e) (hg : g ∉ t) :
      ∫ x in geoCell D e, f (g +ᵥ x) ∂geoCycleMeasure D e S = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    change b (g.val+x) * F (g.val+x) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp (ht x hx g hg)).self_of_nhds,Pi.zero_apply,zero_mul]
  have hfi (g : geoPeriods D e) (_ : g ∈ t) :
      IntegrableOn (fun x => f (g +ᵥ x)) (geoCell D e) (geoCycleMeasure D e S) :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hi).integrableOn
  change (∫ x, f x ∂geoCycleMeasure D e S) = _
  rw [(geoCycle_cell D e S).integral_eq_tsum'' _ hi,tsum_eq_sum hz,← integral_finsetSum t hfi]
  refine setIntegral_congr_fun (geoCell_measurable D e) fun x hx => ?_
  have he : ∑ g ∈ t, b (g.val+x) = 1 :=
    (tsum_eq_sum (fun g hg => (notMem_tsupport_iff_eventuallyEq.mp
      (ht x hx g hg)).self_of_nhds)).symm.trans (h₁ x)
  change ∑ g ∈ t, b (g.val+x) * F (g.val+x) = F x
  simp_rw [fun g : geoPeriods D e => hp _ g.prop,← Finset.sum_mul,he,one_mul]

theorem geo_period_pole (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (ht : IntegralProper P T)
    (hst : T ⊆ S) (hd : dimension P S = dimension P T + 1)
    (hF : Continuous F) (hper : ∀ g ∈ geoPeriods D e, ∀ x, F (g+x) = F x)
    (hp : ∀ y, 0 ≤ F y)
    (hw : ∀ᶠ t in atTop, ContDiff ℝ 2 (w t) ∧ (∀ x, 0 ≤ w t x) ∧
      LocallyIntegrable (k t) (geoCycleMeasure D e S) ∧ 0 ≤ᵐ[geoCycleMeasure D e S] k t ∧
      (∀ᵐ x ∂geoCycleMeasure D e S, -k t x ≤ geoTangentialDiv D e S (∇ (w t)) x) ∧
      (∀ g ∈ geoPeriods D e, ∀ x, k t (g+x) = k t x) ∧
      ∀ z ∈ geoPeriodicLift D e T, ∀ x, Real.exp t * ‖x-z‖^2 ≤ 1 → t/2-C ≤ w t x)
    (hl : ∀ L : Set E, IsCompact L →
      Tendsto (fun t => (∫ x in L, w t x ∂geoCycleMeasure D e S)/t) atTop (𝓝 0))
    (hm : ∃ᶠ t in atTop, (∫ y in geoCell D e, k t y * F y ∂geoCycleMeasure D e S) ≤
      2 * Real.pi * M) :
    (∫ x in geoCell D e, F x ∂geoCycleMeasure D e T) ≤ M := by
  have _ := geoPeriods_discrete D e
  have _ := geoCycle_finite_compacts D e ht
  obtain ⟨b,hb,hc,hb₀,h₁⟩ := geo_periodic_cut (geoPeriods D e) (geoCell_bounded D e)
    (fun x => (geoCell_unique D e x).exists)
  rw [← geo_period_cut_integral D e T hb.continuous hc h₁ hF.locallyIntegrable hper]
  refine geo_cycle_pole D e he hs ht hst hd (hb.continuous.mul hF) hc.mul_right
    (fun _ => mul_nonneg (hb₀ _) (hp _)) (k := k) (C := C) ?_ hl ?_
  · exact hw.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · refine (hm.and_eventually hw).mono ?_
    rintro t ⟨ht',_,_,hk,_,_,hk',_⟩
    rw [← geo_period_cut_integral D e S hb.continuous hc h₁
      (hk.mul_continuous hF) (fun g hg x => by rw [hk' g hg,hper g hg])] at ht'
    simpa only [mul_left_comm (k t _) (b _)] using ht'

end
end Bogomolov