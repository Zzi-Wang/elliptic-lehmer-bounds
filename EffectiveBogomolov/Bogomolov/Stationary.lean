import Bogomolov.Radial
import Bogomolov.TubeVolume

/-! First variation implies monotonicity of normalized volume. No
regularity of the set at the centre or at the sphere is required. -/
open MeasureTheory Filter Set Topology Metric
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ} {c s : ℝ}

def Stationary (σ : Measure E) (T : E → Fin (2*d) → E) : Prop :=
  (∀ᵐ y ∂σ, Orthonormal ℝ (T y)) ∧
  ∀ V : E → E, ContDiff ℝ 1 V → HasCompactSupport V →
    Integrable (tangentialDiv T V) σ ∧ (∫ y, tangentialDiv T V y ∂σ) = 0

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem outside_scale (z y : E) (hs : 0 < s)
    (hy : y ∉ closedBall z (Real.sqrt (2/s))) {a : ℝ} (ha : s/2 ≤ a) :
    1 < a*‖y-z‖^2 := by
  rw [mem_closedBall,dist_eq_norm,not_le] at hy
  have h := pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at h
  have h' := (div_lt_iff₀ hs).mp h
  exact lt_of_lt_of_le (show 1 < s/2 * ‖y-z‖^2 by linarith)
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] in
theorem field_compact (z : E) (hc : c < 1) (hs : 0 < s) :
    HasCompactSupport (radialField z c s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (Real.sqrt (2/s)))
  intro y hy
  by_contra he
  apply hy
  rw [radialField,cutoff_zero hc (outside_scale z y hs he (by linarith : s/2 ≤ s)).le,zero_smul]

private theorem continuous_slice {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y → ℝ}
    (hf : Continuous (fun p : ℝ × Y => f p.1 p.2)) (s : ℝ) : Continuous (f s) :=
  hf.comp (show Continuous (fun y : Y => (s,y)) from continuous_const.prodMk continuous_id)

theorem radial_integrable (d : ℕ) (z : E) (hc : c < 1) (hs : 0 < s) :
    Integrable (radial d z c s) σ := by
  have hh : Continuous (radial d z c s) :=
    continuous_slice (f := radial d z c) (radial_continuous d z c) s
  apply hh.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (Real.sqrt (2/s)))
  intro y hy
  by_contra he
  apply hy
  rw [radial,cutoff_zero hc (outside_scale z y hs he (by linarith : s/2 ≤ s)).le,mul_zero]

set_option maxHeartbeats 600000 in
theorem radial_integral_deriv (d : ℕ) (z : E) (hc : c < 1) (hs : 0 < s) :
    Integrable (radialRate d z c s) σ ∧
    HasDerivAt (fun a => ∫ y, radial d z c a y ∂σ) (∫ y, radialRate d z c s y ∂σ) s := by
  let K := closedBall z (Real.sqrt (2/s))
  let J := Icc (s/2) (2*s)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hJ : IsCompact J := isCompact_Icc
  have hJs : J ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (rate_continuous d z c).continuousOn
  have hF (a : ℝ) : Continuous (radial d z c a) :=
    continuous_slice (f := radial d z c) (radial_continuous d z c) a
  have hG : Continuous (radialRate d z c s) :=
    continuous_slice (f := radialRate d z c) (rate_continuous d z c) s
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := radial d z c) (F' := radialRate d z c) (bound := K.indicator (fun _ => C))
    hJs (Eventually.of_forall fun a => (hF a).aestronglyMeasurable)
    (radial_integrable d z hc hs) hG.aestronglyMeasurable ?_ ?_
    (Eventually.of_forall fun y a _ => radial_deriv d z c a y)
  · refine Eventually.of_forall fun y a ha => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (a,y) ⟨ha,hy⟩
    have hh := outside_scale z y hs hy ha.1
    rw [indicator_of_notMem hy,radialRate,cutoff_zero hc hh.le,cutoff_deriv_zero hc hh]
    simp
  · rw [integrable_indicator_iff hK.measurableSet]
    exact continuousOn_const.integrableOn_compact hK

theorem Stationary.radial_antitone {T : E → Fin (2*d) → E} (hT : Stationary σ T)
    (z : E) (hc : c < 1) :
    AntitoneOn (fun a => ∫ y, radial d z c a y ∂σ) (Ioi (0:ℝ)) := by
  have hd (a : ℝ) (ha : a ∈ Ioi (0:ℝ)) :=
    radial_integral_deriv (σ := σ) d z hc (show 0 < a from ha)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun a ha => (hd a ha).2.continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).2.differentiableAt.differentiableWithinAt) ?_
  intro a ha
  have hp : 0 < a := interior_subset ha
  obtain ⟨hi,he⟩ := hT.2 _ (field_smooth z c a) (field_compact z hc hp)
  rw [(hd a hp).2.deriv]
  have hle := integral_mono_ae (hd a hp).1 (hi.const_mul (a^d / (2*a)))
    (hT.1.mono fun y hy => rate_le_divergence T z y hc hp hy)
  rw [integral_const_mul,he,mul_zero] at hle
  exact hle
end
end Bogomolov
