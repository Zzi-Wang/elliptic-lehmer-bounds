import Bogomolov.MetricTransportEnergy

/-! A uniform admissibility criterion for changing the metric. The
bound is in the ambient norm and applies simultaneously to all curves,
all orbit iterates and all interpolation nodes. -/

open Set MeasureTheory Module
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {F : E → ℝ} {t C : ℝ}

def MetricSecondBound (F : E → ℝ) (C : ℝ) : Prop :=
  ∀ x v, |geoSecond F x v| ≤ C * ‖v‖^2

omit [FiniteDimensional ℝ E] in
theorem metricSecondBound_of_unit (h : ∀ x v, ‖v‖ = 1 → |geoSecond F x v| ≤ C) :
    MetricSecondBound F C := by
  intro x v
  by_cases hv : v = 0
  · simp [hv,geoSecond]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have he : geoSecond F x v = ‖v‖^2 * geoSecond F x u := by
    have h' : geoSecond F x (‖v‖ • u) = ‖v‖^2 * geoSecond F x u := by
      unfold geoSecond
      rw [map_smul,map_smul (fderiv ℝ (fderiv ℝ F) x),pow_two,mul_assoc]
      rfl
    rw [show ‖v‖ • u = v from smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _] at h'
    exact h'
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm C]
  exact mul_le_mul_of_nonneg_left (h x u hu) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem metricSecond_admissible (L : E ≃L[ℝ] Z) (hF : ContDiff ℝ 2 F)
    (hC : MetricSecondBound F C) {r : ℝ} (hr : ∀ z, r * ‖z‖^2 ≤ ‖L z‖^2)
    (ht : |t| * C ≤ Real.pi * r) (y w : Z) (hw : ‖w‖ = 1) :
    |t * geoSecond (F ∘ L.symm) y w| ≤ Real.pi := by
  have h : geoSecond (F ∘ L.symm) y w = geoSecond F (L.symm y) (L.symm w) :=
    geoSecond_linear L.symm.toContinuousLinearMap hF.contDiffAt w
  rw [h,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hr _) Real.pi_pos.le).trans_eq
    (by rw [L.apply_symm_apply,hw,one_pow,mul_one])

variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] {P : A → I → ℂ} (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

theorem metricSecondBound_exists (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) :
    ∃ C : ℝ, 0 ≤ C ∧ MetricSecondBound F C := by
  obtain ⟨B,hB,h⟩ := geoSecond_bound H e F hF hp
  exact ⟨B,hB,metricSecondBound_of_unit h⟩

variable [MeasurableSpace E] [BorelSpace E] {S : Set A}

theorem metricCurve_admissible (he : GeoHermitian H.toKummerPresentation e)
    (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hF : ContDiff ℝ 2 F) (h : ∀ x w, ‖w‖ = 1 → |t * geoSecond F x w| ≤ Real.pi) :
    ∀ᵐ x ∂metricCellMeasure H e S, 0 ≤ metricCurveCurvature H e S F t x := by
  filter_upwards [metricCellMeasure_regular H e hs] with x hr
  obtain ⟨g,B,hx,_,hB,hm⟩ := metricCurve_disc H e he hs hd hr
  have h₁ := (abs_le.mp (h x (B 1) (by rw [B.norm_map,norm_one]))).1
  have h₂ := (abs_le.mp (h x (B Complex.I) (by rw [B.norm_map,Complex.norm_I]))).1
  rw [metricCurveCurvature,geoTangentialDiv,metricDisk_trace B
    (metricDisk_plane H e hx hB hm hs hd hr),geoGradient_derivative hF,geoGradient_derivative hF,
    ← mul_div_assoc,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (by positivity)]
  unfold geoSecond at h₁ h₂
  linarith

variable {H} [MeasurableSpace Z] [BorelSpace Z] (D : MetricPresentation H J Z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricPresentation.admissible (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hF : ContDiff ℝ 2 F) (hC : MetricSecondBound F C)
    {r : ℝ} (hr : ∀ z, r * ‖z‖^2 ≤ ‖D.change e z‖^2) (ht : |t| * C ≤ Real.pi * r) :
    ∀ᵐ x ∂metricCellMeasure D.model D.axes S, 0 ≤
      metricCurveCurvature D.model D.axes S (F ∘ (D.change e).symm) t x :=
  metricCurve_admissible D.model D.axes D.hermitian (D.proper hs)
    ((D.dimension_eq hs.integral).trans hd) (hF.comp (D.change e).symm.contDiff)
    (metricSecond_admissible _ hF hC hr ht)

end
end Bogomolov
