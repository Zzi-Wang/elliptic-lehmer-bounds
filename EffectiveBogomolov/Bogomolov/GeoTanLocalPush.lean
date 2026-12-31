import Bogomolov.GeoTanSignedPush
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! On one injective patch of constant Jacobian sign the signed
density is the indicator of the image multiplied by that sign. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory Metric
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {s : Set W} {q : W → W}

def geoSignedDet (q : W → W) (x : W) := (fderiv ℝ q x).det

theorem geo_signed_injective (μ : Measure W) [μ.IsAddHaarMeasure] (hm : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ q x) (hinj : InjOn q s)
    (hi : IntegrableOn (geoSignedDet q) s μ)
    (a : ℤ) (ha : ‖(a:ℝ)‖ = 1) (he : ∀ x ∈ s, geoSignedDet q x = |geoSignedDet q x| * a) :
    GeoSignedPush (μ.restrict s) μ (geoSignedDet q) q := by
  let U := q '' s
  let m := U.indicator (fun _ => (a:ℝ))
  have hc : ContinuousOn q s := continuousOn_of_forall_continuousAt fun _ hx => (hd _ hx).continuousAt
  have hu : MeasurableSet U := hm.image_of_continuousOn_injOn hc hinj
  have hf (x) (hx : x ∈ s) := (hd _ hx).hasFDerivAt.hasFDerivWithinAt (s := s)
  have hmi : Integrable m μ := by
    rw [show m = U.indicator (fun _ => (a:ℝ)) from rfl,integrable_indicator_iff hu]
    refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm hf hinj _).mpr ?_
    exact hi.congr (ae_restrict_mem hm |>.mono fun x hx => he x hx)
  refine ⟨m,hmi,ae_of_all _ fun x => ?_,?_,fun f _ _ => ?_⟩
  · by_cases hx : x ∈ U
    · exact ⟨a,(Set.indicator_of_mem hx (fun _ => (a:ℝ))).symm⟩
    · exact ⟨0,by rw [Int.cast_zero]; exact (Set.indicator_of_notMem hx _).symm⟩
  · have hnorm : (fun x => ‖m x‖) = U.indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : x ∈ U <;> simp [m,hx,ha]
    rw [hnorm,integral_indicator hu,show U = q '' s from rfl,
      integral_image_eq_integral_abs_det_fderiv_smul μ hm hf hinj]
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => by simp [geoSignedDet]))
  · have hmul : (fun x => m x * f x) = U.indicator (fun x => a * f x) :=
      funext fun _ => (Set.indicator_mul_left U (fun _ => (a:ℝ)) f).symm
    rw [hmul,integral_indicator hu,show U = q '' s from rfl,
      integral_image_eq_integral_abs_det_fderiv_smul μ hm hf hinj]
    exact setIntegral_congr_fun hm fun x hx =>
      (congrArg (· * f (q x)) (he x hx)).trans (mul_assoc _ _ _)

omit [MeasurableSpace W] [BorelSpace W] in
theorem geo_signed_near {x : W} (hq : AnalyticAt ℝ q x) (hn : geoSignedDet q x ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn q U ∧ ∃ a : ℤ, ‖(a:ℝ)‖ = 1 ∧
      ∀ y ∈ U, geoSignedDet q y = |geoSignedDet q y| * a := by
  let L := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ q x).toLinearMap)
    (isUnit_iff_ne_zero.mpr hn)).toContinuousLinearEquiv
  have heL : L.toContinuousLinearMap = fderiv ℝ q x :=
    ContinuousLinearMap.ext fun z => LinearMap.equivOfIsUnitDet_apply _ _
  have hd : HasStrictFDerivAt q L.toContinuousLinearMap x := heL.symm ▸ hq.hasStrictFDerivAt
  have hc : ContinuousAt (geoSignedDet q) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hq.fderiv.continuousAt
  have hs : ∃ a : ℤ, ‖(a:ℝ)‖ = 1 ∧ ∀ᶠ y in 𝓝 x,
      geoSignedDet q y = |geoSignedDet q y| * a := by
    rcases lt_or_gt_of_ne hn with h|h
    · refine ⟨-1,by norm_num,?_⟩
      filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      rw [abs_of_neg hy]
      norm_num
    · refine ⟨1,by norm_num,?_⟩
      filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      rw [abs_of_pos hy]
      norm_num
  obtain ⟨a,ha,he⟩ := hs
  obtain ⟨U,hU,ho,hx⟩ := _root_.eventually_nhds_iff.mp (hd.eventually_left_inverse.and he)
  refine ⟨U,ho,hx,?_,a,ha,fun y hy => (hU y hy).2⟩
  intro y hy z hz h
  exact (hU _ hy).1.symm.trans ((congrArg _ h).trans (hU _ hz).1)

end
end Bogomolov