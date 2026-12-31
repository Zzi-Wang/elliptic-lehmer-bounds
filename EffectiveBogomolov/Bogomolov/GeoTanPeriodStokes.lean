import Bogomolov.GeoTanStokes
import Bogomolov.GeoTanPeriodize
import Bogomolov.GeoTanCellRep

/-! Compactly supported Stokes descends to the period cell. A locally
finite periodization permits a finite sum of derivatives on the
entire bounded cell, including boundary representatives. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem geoProjTrace_finset (W : Submodule ℝ E) (t : Finset ι) (L : ι → E →L[ℝ] E) :
    geoProjTrace W (∑ i ∈ t, L i) = ∑ i ∈ t, geoProjTrace W (L i) := by
  let b := stdOrthonormalBasis ℝ E
  have he (x : E) : (∑ i ∈ t, L i) x = ∑ i ∈ t, L i x :=
    map_sum (ContinuousLinearMap.apply ℝ E x) L t
  simp only [geoProjTrace_sum b,he,inner_sum]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℝ E] in
theorem geoPeriodize_cut (Γ : AddSubgroup E) {b : E → ℝ} (hb : ∀ x, geoPeriodize Γ b x = 1)
    {V : E → E} (hp : ∀ g : Γ, ∀ x, V (g.val+x) = V x) : geoPeriodize Γ (b • V) = V := by
  funext x
  unfold geoPeriodize
  have h : Summable (fun g : Γ => b (g.val+x)) := by
    by_contra hn
    exact one_ne_zero ((hb x).symm.trans (tsum_eq_zero_of_not_summable hn))
  simp only [Pi.smul_apply',hp,h.tsum_smul_const]
  exact (congrArg (fun a : ℝ => a • V x) (hb x)).trans (one_smul ℝ _)

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geoTangentialDiv_periodize (S : Set A) {W : E → E} (hw : ContDiff ℝ 1 W)
    (t : Finset (geoPeriods D e)) {x : E}
    (h : geoPeriodize (geoPeriods D e) W =ᶠ[𝓝 x] fun y => ∑ g ∈ t, W (g.val+y)) :
    geoTangentialDiv D e S (geoPeriodize (geoPeriods D e) W) x =
      ∑ g ∈ t, geoTangentialDiv D e S W (g.val+x) := by
  have hd (g : geoPeriods D e) (_ : g ∈ t) :
      HasFDerivAt (fun y => W (g.val+y)) (fderiv ℝ W (g.val+x)) x :=
    ((hw.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_add g.val))
  rw [geoTangentialDiv,h.fderiv_eq,(HasFDerivAt.fun_sum hd).fderiv,geoProjTrace_finset]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [geoTangentialDiv,geoLiftPlane,geoLiftPlane,map_add,
    show geoUniform D e g.val = 0 from g.prop,zero_add]

variable [MeasurableSpace E] [BorelSpace E]

theorem geoFirstVariation_cell (hs : IntegralProper P S) {W : E → E}
    (hw : ContDiff ℝ 1 W) (hc : HasCompactSupport W) :
    ∫ x in geoCell D e, geoTangentialDiv D e S (geoPeriodize (geoPeriods D e) W) x
      ∂geoCycleMeasure D e S = geoFirstVariation D e S W := by
  have _ := geoPeriods_discrete D e
  have _ := geoPeriods_countable D e
  have _ := geoCycle_periodic D e S
  obtain ⟨t,hf,he⟩ := geoPeriodize_local (geoPeriods D e) (geoCell_bounded D e) hc
  let f := geoTangentialDiv D e S W
  have hi := geoTangentialDiv_integrable D e hs hw hc
  have hz (g : geoPeriods D e) (hg : g ∉ t) :
      ∫ x in geoCell D e, f (g +ᵥ x) ∂geoCycleMeasure D e S = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact geoTangentialDiv_zero D e S (hf x hx g hg)
  have ht (g : geoPeriods D e) (_ : g ∈ t) :
      IntegrableOn (fun x => f (g +ᵥ x)) (geoCell D e) (geoCycleMeasure D e S) :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hi).integrableOn
  rw [geoFirstVariation,(geoCycle_cell D e S).integral_eq_tsum'' _ hi,tsum_eq_sum hz,
    ← integral_finsetSum t ht]
  refine setIntegral_congr_fun (geoCell_measurable D e) fun x hx =>
    geoTangentialDiv_periodize D e S hw t (he x hx)

theorem geo_period_stokes (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {V : E → E} (hv : ContDiff ℝ 1 V)
    (hp : ∀ g : geoPeriods D e, ∀ x, V (g.val+x) = V x) :
    ∫ x in geoCell D e, geoTangentialDiv D e S V x ∂geoCycleMeasure D e S = 0 := by
  have _ := geoPeriods_discrete D e
  obtain ⟨b,hb,hc,_,h⟩ := geo_periodic_cut (geoPeriods D e) (geoCell_bounded D e)
    (fun x => (geoCell_unique D e x).exists)
  rw [← geoPeriodize_cut _ h hp,geoFirstVariation_cell D e hs (hb.smul hv) hc.smul_right]
  exact geo_stokes D e he hs (hb.smul hv) hc.smul_right

end
end Bogomolov