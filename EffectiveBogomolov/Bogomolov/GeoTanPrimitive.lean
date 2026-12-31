import Bogomolov.Stationary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! A nonnegative radial primitive of the stationary cutoff. Its
gradient is exactly the radial test field up to a scalar, and it
is bounded by the cutoff on the positive half-line. -/
namespace Bogomolov
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Gradient
noncomputable section

def geoPrimitive (c s : ℝ) := ∫ t in s..1, cutoff c t

theorem geoPrimitive_zero {c s : ℝ} (hc : c < 1) (hs : 1 ≤ s) : geoPrimitive c s = 0 := by
  have h : EqOn (cutoff c) (fun _ => 0) (uIcc s 1) := by
    rw [uIcc_of_ge hs]
    exact fun _ h => cutoff_zero hc h.1
  rw [geoPrimitive,intervalIntegral.integral_congr h]
  simp

theorem geoPrimitive_bounds {c s : ℝ} (hc : c < 1) (hs : 0 ≤ s) :
    0 ≤ geoPrimitive c s ∧ geoPrimitive c s ≤ cutoff c s := by
  rcases le_total 1 s with h|h
  · rw [geoPrimitive_zero hc h,cutoff_zero hc h]
    exact ⟨le_rfl,le_rfl⟩
  have h' := (cutoff_smooth c).continuous
  exact ⟨intervalIntegral.integral_nonneg h (fun _ _ => Real.smoothTransition.nonneg _),
    (intervalIntegral.integral_mono_on h (h'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun _ ht => cutoff_antitone hc ht.1)).trans
      (by rw [intervalIntegral.integral_const,smul_eq_mul]
          exact mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (by linarith))⟩

theorem geoPrimitive_deriv (c s : ℝ) : HasDerivAt (geoPrimitive c) (-cutoff c s) s := by
  have h := (cutoff_smooth c).continuous
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem geoPrimitive_smooth (c : ℝ) : ContDiff ℝ 1 (geoPrimitive c) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (geoPrimitive_deriv _ _).differentiableAt,?_⟩
  rw [show deriv (geoPrimitive c) = -cutoff c from funext fun x => (geoPrimitive_deriv c x).deriv]
  exact (cutoff_smooth c).continuous.neg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c s : ℝ}

def geoRadialPrimitive (z : E) (c s : ℝ) (y : E) := geoPrimitive c (s*‖y-z‖^2)

theorem geoRadialPrimitive_smooth (z : E) (c s : ℝ) : ContDiff ℝ 1 (geoRadialPrimitive z c s) :=
  (geoPrimitive_smooth c).comp
    ((contDiff_const (c := s)).mul ((contDiff_id.sub (contDiff_const (c := z))).norm_sq ℝ))

theorem geoRadialPrimitive_deriv (z y v : E) (c s : ℝ) :
    fderiv ℝ (geoRadialPrimitive z c s) y v = -2*s * ⟪v,radialField z c s y⟫ := by
  have hu := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z).norm_sq.const_smul s
  have h := (geoPrimitive_deriv c (s*‖y-z‖^2)).comp_hasFDerivAt y hu
  rw [show fderiv ℝ (geoRadialPrimitive z c s) y = _ from h.fderiv]
  change -cutoff c (s*‖y-z‖^2) * (s * ((2:ℕ) • ⟪y-z,v⟫)) = _
  rw [radialField,real_inner_smul_right,real_inner_comm v (y-z),two_smul]
  ring

theorem geoRadialPrimitive_compact [FiniteDimensional ℝ E] (z : E) (hc : c < 1) (hs : 0 < s) :
    HasCompactSupport (geoRadialPrimitive z c s) := by
  have _ := FiniteDimensional.proper_real E
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (Real.sqrt (1/s)))
  intro y hy
  by_contra hn
  apply hy
  apply geoPrimitive_zero hc
  rw [mem_closedBall,dist_eq_norm,not_le] at hn
  have h := pow_lt_pow_left₀ hn (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at h
  rw [mul_comm]
  exact ((div_lt_iff₀ hs).mp h).le

theorem geoGradient_smooth [CompleteSpace E] {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (∇ w) :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hw.fderiv_right (by norm_num))

theorem geoGradient_derivative [CompleteSpace E] {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (x u v : E) :
    ⟪v,fderiv ℝ (∇ w) x u⟫ = fderiv ℝ (fderiv ℝ w) x u v := by
  let T := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt (∇ w) (T.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    T.hasFDerivAt.comp x (((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
  rw [h.fderiv,real_inner_comm,← toDual_apply_apply]
  exact DFunLike.congr_fun ((toDual ℝ E).apply_symm_apply (fderiv ℝ (fderiv ℝ w) x u)) v

end
end Bogomolov