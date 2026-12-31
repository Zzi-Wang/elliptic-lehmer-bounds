import Bogomolov.GeoTanUILog

/-! Integrability of arbitrary periodic logarithmic potentials on
a complex subvariety, including along the singular locus. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem geo_log_integrable (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (h₀ : ∀ x, 0 ≤ g x) (hgp : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x)
    {M : ℝ} (hM : 0 ≤ M)
    (hl : ∀ᵐ x ∂geoCycleMeasure D e S, 0 < g x ∧ geoLap D e S (geoLogNorm g) x ≤ M) :
    Integrable (geoLogNorm g) (metricCellMeasure D e S) := by
  have _ := metricCellMeasure_finite D e hs
  obtain ⟨B,hB,hb⟩ := geo_periodic_bound D e hg.continuous hgp
  obtain ⟨δ,hδ,hu⟩ := geo_log_l1_bound D e he hs zero_lt_one
  let U := fun n : ℕ => {x | g x ≤ Real.exp (-(n:ℝ))}
  have hm (n) : MeasurableSet (U n) := measurableSet_le hg.continuous.measurable measurable_const
  have ht : Tendsto (fun n => (metricCellMeasure D e S).real (U n)) atTop (𝓝 0) := by
    refine geo_bad_measure hm (ae_restrict_of_ae (hl.mono fun x hx => ?_))
    exact ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hx.1)).mono fun _ h => not_le.mpr h
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine (hu _ (hm n) (le_of_lt hn) g hg h₀ hgp M hM hl (B+n) (by positivity) ?_ ?_).1
  · intro x
    have h : g x ≤ B := (le_abs_self _).trans (hb _)
    linarith [Real.add_one_le_exp (2*(B+n)),Nat.cast_nonneg (α := ℝ) n]
  · intro x _ hx
    have hh : Real.exp (-(n:ℝ)) < g x := not_le.mp hx
    have h := Real.log_le_log (Real.exp_pos _) hh.le
    rw [Real.log_exp] at h
    exact ⟨(Real.exp_pos _).trans hh,by unfold geoLogNorm; linarith [Nat.cast_nonneg (α := ℝ) n]⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem geoLap_bound (S : Set A) {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖geoLap D e S F x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := geo_periodic_bound D e ((geoGradient_smooth hf).continuous_fderiv one_ne_zero)
    (geo_fderiv_periodic ((geoGradient_smooth hf).differentiable one_ne_zero)
      (geo_gradient_periodic hf hp))
  exact ⟨finrank ℝ E * C,by positivity,fun x => (geoTangentialDiv_bound D e S _ x).trans
    (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))⟩

theorem geoLap_mul_integrable (hs : IntegralProper P S)
    {u : E → ℝ} (hi : Integrable u (metricCellMeasure D e S))
    {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) :
    Integrable (fun x => u x * geoLap D e S F x) (metricCellMeasure D e S) := by
  obtain ⟨_,_,h⟩ := geoLap_bound D e S hf hp
  exact hi.mul_bdd (geoCell_integrable D e (geoLap_local D e hs hf)).aestronglyMeasurable
    (ae_of_all _ h)

end
end Bogomolov