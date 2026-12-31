import Bogomolov.MetricTransportDisc

/-! Tangential trace and Laplacian under change of polarization on a
curve. Both sides use the canonical orthonormal coordinates attached
to the corresponding projective presentation. -/

open Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z]

theorem metricSecond_change (L : E ≃L[ℝ] Z) {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (x v : E) (w : Z) (r : ℝ) (h : L v = r • w) :
    r^2 * ⟪w,fderiv ℝ (∇ (F ∘ L.symm)) (L x) w⟫ =
      ⟪v,fderiv ℝ (∇ F) x v⟫ := by
  have hv : L.symm (r • w) = v := by rw [← h,L.symm_apply_apply]
  have h' := metricHessian_linear L.symm.toContinuousLinearMap
    (x := L x) hF.contDiffAt (r • w) (r • w)
  rw [geoGradient_derivative (hF.comp L.symm.contDiff),geoGradient_derivative hF]
  change fderiv ℝ (fderiv ℝ (F ∘ L.symm)) (L x) (r • w) (r • w) =
    fderiv ℝ (fderiv ℝ F) (L.symm (L x)) (L.symm (r • w)) (L.symm (r • w)) at h'
  rw [hv,L.symm_apply_apply,map_smul,map_smul] at h'
  rw [pow_two,mul_assoc]
  exact h'

variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] {P : A → I → ℂ} {H : PolarizedModel P}
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (D : MetricPresentation H J Z)
    (he : GeoHermitian H.toKummerPresentation e) {S : Set A} {x : E}
    (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular P S)

include he hs hd hr in
theorem MetricPresentation.dilation_trace :
    D.dilation e S x =
      geoProjTrace (geoLiftPlane H e S x) (geoGramOp (D.change e).toContinuousLinearMap) / 2 := by
  obtain ⟨g,B,hx,hg,hB,hm⟩ := metricCurve_disc H e he hs hd hr
  obtain ⟨C,hc⟩ := D.scaled_disc e hg hB
  rw [D.dilation_disc e hx hg hB hm hs hd hr,
    metricDisk_trace B (metricDisk_plane H e hx hB hm hs hd hr)]
  simp only [geoGramOp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq,ContinuousLinearEquiv.coe_coe]
  have h : ‖D.change e (B Complex.I)‖ = ‖D.change e (B 1)‖ := by
    rw [hc Complex.I,norm_smul,C.norm_map,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_norm]
  rw [h]
  ring


include he hs hd hr in
theorem MetricPresentation.laplacian {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hr' : geoUniform H e x ∈ geoRegular D.coords S) :
    D.dilation e S x * geoTangentialDiv D.model D.axes S (∇ (F ∘ (D.change e).symm))
      (D.change e x) = geoTangentialDiv H e S (∇ F) x := by
  obtain ⟨g,B,hx,hg,hB,hm⟩ := metricCurve_disc H e he hs hd hr
  obtain ⟨C,hc⟩ := D.scaled_disc e hg hB
  have hr₀ : ‖D.change e (B 1)‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((D.change e).map_ne_zero_iff.mpr (norm_pos_iff.mp (by rw [B.norm_map,norm_one]; exact one_pos)))
  have hπ := D.image_disc e hx hB hm hs hd hr' C hr₀ hc
  rw [D.dilation_disc e hx hg hB hm hs hd hr,geoTangentialDiv,geoTangentialDiv,
    metricDisk_trace B (metricDisk_plane H e hx hB hm hs hd hr),metricDisk_trace C hπ,mul_add]
  exact congrArg₂ (· + ·) (metricSecond_change _ hF x _ _ _ (hc 1))
    (metricSecond_change _ hF x _ _ _ (hc Complex.I))

end
end Bogomolov
