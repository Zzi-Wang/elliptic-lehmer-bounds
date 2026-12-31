import Bogomolov.GeoTanPLRegular

/-! The periodic logarithmic formula for a test function whose
tangential Laplacian is integrable against the polar potential. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {σ : Measure E} {g J : E → ℝ} {B : ℝ}

theorem geoSmoothing_integral (hg : ContDiff ℝ 2 g) (h₀ : ∀ x, 0 ≤ g x)
    (hB : ∀ x, g x ≤ B) (hp : ∀ᵐ x ∂σ, 0 < g x)
    (hJ : Integrable J σ) (hi : Integrable (fun x => geoLogNorm g x * J x) σ) :
    Tendsto (fun t => ∫ x, geoSmoothing g t x * J x ∂σ) atTop
      (𝓝 (∫ x, geoLogNorm g x * J x ∂σ)) := by
  let C := Real.log (B+1)/2
  have hc : 0 ≤ C := div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_left ((h₀ 0).trans (hB 0)))) (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖J x‖ + ‖geoLogNorm g x * J x‖)
    (Eventually.of_forall fun t => (geoSmoothing_smooth hg h₀ t).continuous.aestronglyMeasurable.mul
      hJ.aestronglyMeasurable) ?_ ((hJ.norm.const_mul _).add hi.norm)
    (hp.mono fun x hx => (geoSmoothing_tendsto hx).mul_const _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  filter_upwards [hp] with x hx
  have hh : 0 ≤ C + geoSmoothing g t x := (geoSmoothing_bounds (h₀ x) (hB x) ht).1
  have hu : ‖geoSmoothing g t x‖ ≤ C + ‖geoLogNorm g x‖ := by
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [norm_nonneg (geoLogNorm g x)]
    · exact (geoSmoothing_le hx t).trans ((le_abs_self _).trans (le_add_of_nonneg_left hc))
  rw [norm_mul,norm_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

variable [FiniteDimensional ℝ E]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S T : Set A} {F R : E → ℝ}

theorem geo_plelong (he : GeoHermitian D.toKummerPresentation e)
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
    (hi : IntegrableOn (fun x => geoLogNorm g x * geoLap D e S F x) (geoCell D e)
      (geoCycleMeasure D e S)) :
    2 * Real.pi * (∫ x in geoCell D e, F x ∂geoCycleMeasure D e T) ≤
      (∫ x in geoCell D e, R x * F x ∂geoCycleMeasure D e S) -
      (∫ x in geoCell D e, geoLogNorm g x * geoLap D e S F x ∂geoCycleMeasure D e S) := by
  obtain ⟨B,_,hb⟩ := geo_periodic_bound D e hg.continuous hgp
  have hu := geoSmoothing_integral hg h₀ (B := B) (fun x => (le_abs_self _).trans (hb x))
    (ae_restrict_of_ae (hL.mono fun _ h => h.1))
    (geoCell_integrable D e (geoLap_local D e hs hF)) hi
  by_contra! h
  obtain ⟨M,h₁,h₂⟩ := exists_between h
  have hπ : 0 < 2*Real.pi := by positivity
  have hlim := hu.const_sub (∫ x in geoCell D e, R x * F x ∂geoCycleMeasure D e S)
  have hv := geo_plelong_regular D e he hs ht hst hd hF hper hp hg hgp h₀ hT hR hRp hL
    (M := M/(2*Real.pi)) (by
      rw [mul_div_cancel₀ _ hπ.ne']
      exact (hlim.eventually (gt_mem_nhds h₁)).frequently.mono fun _ h => le_of_lt h)
  exact not_lt.mpr ((le_div_iff₀' hπ).mp hv) h₂

end
end Bogomolov