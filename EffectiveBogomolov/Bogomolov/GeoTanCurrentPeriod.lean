import Bogomolov.GeoTanCurrentCut
import Bogomolov.GeoTanPeriodStokes

/-! Local-to-global and periodic descent of differential tests for
the singular geometric measure. Almost everywhere periodicity of
the coefficients is sufficient. -/
namespace Bogomolov
open Set Filter Topology Metric Module MeasureTheory
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (J : GeoCurrent (geoCycleMeasure D e S) W)

theorem geo_current_stokes (hs : IntegralProper P S)
    (hl : ∀ a : E, geoUniform D e a ∈ geoRegularOpen P S →
      ∃ U ∈ 𝓝 a, ∀ g, ContDiff ℝ 1 g → tsupport g ⊆ U → J.test g = 0)
    {f : E → W} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : J.test f = 0 := by
  have _ := geoCycle_finite_compacts D e hs
  let Z := geoPeriodicLift D e (geoBad P S)
  have hoff (V : E → W) (hv : ContDiff ℝ 1 V) (hV : HasCompactSupport V)
      (h : ∀ x ∈ tsupport V, x ∉ Z) : J.test V = 0 := by
    refine J.local_zero hv hV ?_
    intro x hx
    by_cases hm : geoUniform D e x ∈ S
    · exact hl x ⟨hm,h _ hx⟩
    · let U := (geoPeriodicLift D e S)ᶜ
      refine ⟨U,(geoPeriodicLift_closed D e hs.closed).isOpen_compl.mem_nhds hm,
        fun g _ hs' => ?_⟩
      apply integral_eq_zero_of_ae
      filter_upwards [geoCycle_mem D e hs.closed] with y hy
      exact J.off_support (fun h' => hs' h' hy)
  by_cases h0 : dimension P S = 0
  · refine hoff f hf hc fun y _ hy => ?_
    have hlt := geoBad_dim D.closed D.nonzero hs.closed hs.integral ⟨_,hy⟩
    omega
  let n := 2 * dimension P S - 1
  have hd : 2 * dimension P S = n+1 := by unfold n; omega
  have hn : 0 < n := by unfold n; omega
  have hz : Measure.hausdorffMeasure (n:ℝ) Z = 0 := by
    refine geo_proper_subset_null D e hs (geoBad_closed P S)
      (geoBad_strict D.closed D.nonzero hs.closed hs.integral) ?_
    rw [hd,Nat.cast_add,Nat.cast_one]
    linarith
  obtain ⟨B,hB,hg⟩ := geoCycle_growth D e hs hc.isCompact
  rw [hd] at hg
  exact J.remove (geoPeriodicLift_closed D e (geoBad_closed P S)) hn hz hoff hf hc hB hg

theorem geo_current_periodize (hs : IntegralProper P S)
    (hp : ∀ g : geoPeriods D e, ∀ᵐ y ∂geoCycleMeasure D e S, J.field (g.val+y) = J.field y)
    {f : E → W} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x in geoCell D e, J.field x (fderiv ℝ (geoPeriodize (geoPeriods D e) f) x)
      ∂geoCycleMeasure D e S = J.test f := by
  have _ := geoPeriods_discrete D e
  have _ := geoPeriods_countable D e
  have _ := geoCycle_periodic D e S
  have _ := geoCycle_finite_compacts D e hs
  obtain ⟨t,hg,he⟩ := geoPeriodize_local (geoPeriods D e) (geoCell_bounded D e) hc
  let H := fun y => J.field y (fderiv ℝ f y)
  have hi := J.integrable hf hc
  have hz (g : geoPeriods D e) (h : g ∉ t) :
      ∫ x in geoCell D e, H (g +ᵥ x) ∂geoCycleMeasure D e S = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact J.off_support (hg x hx g h)
  have ht (g : geoPeriods D e) (_ : g ∈ t) :
      IntegrableOn (fun x => H (g +ᵥ x)) (geoCell D e) (geoCycleMeasure D e S) :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hi).integrableOn
  rw [GeoCurrent.test,(geoCycle_cell D e S).integral_eq_tsum'' _ hi,tsum_eq_sum hz,
    ← integral_finsetSum t ht]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (geoCell_measurable D e),
    ae_restrict_of_ae (ae_all_iff.mpr hp)] with x hx h
  have hd (g : geoPeriods D e) (_ : g ∈ t) :
      HasFDerivAt (fun y => f (g.val+y)) (fderiv ℝ f (g.val+x)) x :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_add g.val))
  rw [(he x hx).fderiv_eq,(HasFDerivAt.fun_sum hd).fderiv,map_sum]
  exact Finset.sum_congr rfl fun g _ => (congrArg (fun r => r (fderiv ℝ f (g.val+x))) (h g)).symm

theorem geo_current_periodic (hs : IntegralProper P S)
    (hl : ∀ a : E, geoUniform D e a ∈ geoRegularOpen P S →
      ∃ U ∈ 𝓝 a, ∀ g, ContDiff ℝ 1 g → tsupport g ⊆ U → J.test g = 0)
    (hp : ∀ g : geoPeriods D e, ∀ᵐ y ∂geoCycleMeasure D e S, J.field (g.val+y) = J.field y)
    {f : E → W} (hf : ContDiff ℝ 1 f) (h : ∀ g : geoPeriods D e, ∀ y, f (g.val+y) = f y) :
    ∫ x in geoCell D e, J.field x (fderiv ℝ f x) ∂geoCycleMeasure D e S = 0 := by
  have _ := geoPeriods_discrete D e
  obtain ⟨b,hb,hc,_,h'⟩ := geo_periodic_cut (geoPeriods D e) (geoCell_bounded D e)
    (fun x => (geoCell_unique D e x).exists)
  have he : geoPeriodize (geoPeriods D e) (b • f) = f := by
    funext x
    unfold geoPeriodize
    have ht : Summable (fun g : geoPeriods D e => b (g.val+x)) := by
      by_contra hn
      exact one_ne_zero ((h' x).symm.trans (tsum_eq_zero_of_not_summable hn))
    simp only [Pi.smul_apply',h,ht.tsum_smul_const]
    exact (congrArg (fun a : ℝ => a • f x) (h' x)).trans (one_smul ℝ _)
  rw [← he,geo_current_periodize D e J hs hp (hb.smul hf) hc.smul_right]
  exact geo_current_stokes D e J hs hl (hb.smul hf) hc.smul_right

end
end Bogomolov