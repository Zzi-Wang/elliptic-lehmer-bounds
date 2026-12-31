import Bogomolov.GeoTanPLGreen

/-! Poincaré–Lelong for regularized logarithmic potentials on integral
complex subvarieties. The comparison is made on one period cell. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S T : Set A} {g F R : E → ℝ} {M : ℝ}

theorem geo_plelong_regular (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (ht : IntegralProper P T)
    (hst : T ⊆ S) (hd : dimension P S = dimension P T + 1)
    (hF : ContDiff ℝ 2 F) (hper : ∀ g ∈ geoPeriods D e, ∀ x, F (g+x) = F x)
    (hp : ∀ y, 0 ≤ F y)
    (hg : ContDiff ℝ 2 g) (hgp : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x)
    (h₀ : ∀ x, 0 ≤ g x) (hT : ∀ x ∈ geoPeriodicLift D e T, g x = 0)
    (hR : LocallyIntegrable R (geoCycleMeasure D e S))
    (hRp : ∀ z ∈ geoPeriods D e, ∀ x, R (z+x) = R x)
    (hL : ∀ᵐ x ∂geoCycleMeasure D e S,
      0 < g x ∧ 0 ≤ R x ∧ geoLap D e S (geoLogNorm g) x ≤ R x)
    (hm : ∃ᶠ t in atTop, (∫ x in geoCell D e, R x * F x ∂geoCycleMeasure D e S) -
      (∫ x in geoCell D e, geoSmoothing g t x * geoLap D e S F x ∂geoCycleMeasure D e S)
        ≤ 2 * Real.pi * M) :
    (∫ x in geoCell D e, F x ∂geoCycleMeasure D e T) ≤ M := by
  have _ := geoCycle_finite_compacts D e hs
  obtain ⟨B,hB,hb⟩ := geo_periodic_bound D e hg.continuous hgp
  have hb' (x) : g x ≤ B := (le_abs_self _).trans (hb x)
  obtain ⟨C,hC,hc⟩ := geo_periodic_quadratic D e hg h₀ hgp
  let w := fun t x => Real.log (B+1)/2 + geoSmoothing g t x
  let k := fun t x => R x - geoLap D e S (geoSmoothing g t) x
  have hp' (t) (z) (hz : z ∈ geoPeriods D e) (x) :
      geoSmoothing g t (z+x) = geoSmoothing g t x := by simp [geoSmoothing,hgp z hz]
  have hu := geoSmoothing_smooth hg h₀
  have hv (t) : geoLap D e S (w t) = geoLap D e S (geoSmoothing g t) :=
    geoLap_const_add D e S _ _
  refine geo_period_pole D e he hs ht hst hd hF.continuous hper hp
    (w := w) (k := k) (C := Real.log (C+1)/2) ?_
    (geoSmoothing_sublinear hg h₀ hb' (hL.mono fun _ h => h.1)) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    refine ⟨contDiff_const.add (hu _),fun x => (geoSmoothing_bounds (h₀ x) (hb' x) ht').1,
      hR.sub (geoLap_local D e hs (hu _)),?_,?_,?_,?_⟩
    · filter_upwards [hL] with x hx
      change 0 ≤ R x - geoLap D e S (geoSmoothing g t) x
      rw [sub_nonneg,← hv]
      exact geoSmoothing_trace _ hg.contDiffAt hx.1 t _ hx.2.1 hx.2.2
    · filter_upwards [hL] with x hx
      change -(R x - geoLap D e S (geoSmoothing g t) x) ≤ geoLap D e S (w t) x
      rw [hv]
      linarith [hx.2.1]
    · intro z hz x
      unfold k
      rw [hRp z hz,geoLap_periodic D e S (hu _) (hp' _) z hz]
    · intro z hz x h
      exact (geoSmoothing_pole (h₀ x) hC (hc z (hT z hz) x) h).trans
        (le_add_of_nonneg_left (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)))
  · refine hm.mono fun t h => ?_
    simp only [k,sub_mul]
    rw [integral_sub (geoCell_integrable D e (hR.mul_continuous hF.continuous))
      (geoCell_integrable D e ((geoLap_local D e hs (hu _)).mul_continuous hF.continuous)),
      geo_green_identity D e he hs (hu _) hF (hp' _) hper]
    exact h

end
end Bogomolov