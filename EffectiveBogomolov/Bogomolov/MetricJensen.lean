import Bogomolov.MetricSmooth
import Mathlib.Analysis.Complex.JensenFormula

/-! Jensen's inequality on analytic discs for the logarithmic maximum
norm. The value of the real logarithm at zero must be treated on the
circle when the maximizing coordinate has isolated zeros. -/

open Filter Function MeromorphicOn Metric Real Set Topology MvPolynomial
namespace Bogomolov
noncomputable section
variable {c : ℂ} {R : ℝ} {I : Type*} [Fintype I]

theorem metric_jensen {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hc : f c ≠ 0) (hR : 0 < R) :
    Real.log ‖f c‖ ≤ circleAverage (fun z => Real.log ‖f z‖) c R := by
  rw [hf.circleAverage_log_norm hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall c |R|
  · apply mul_nonneg (by exact_mod_cast hf.divisor_nonneg z)
    by_cases he : z = c
    · simp [he]
    have hp : 0 < ‖c-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    rw [mem_closedBall,dist_eq_norm',abs_of_pos hR] at hz
    exact Real.log_nonneg (by rw [← div_eq_mul_inv]; exact (one_le_div hp).mpr hz)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    simp

theorem metric_log_submean {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hc : f c ≠ 0) (hR : 0 < R) {g : ℂ → ℝ} (hg : CircleIntegrable g c R)
    (hle : ∀ z ∈ sphere c |R|, f z ≠ 0 → Real.log ‖f z‖ ≤ g z) :
    Real.log ‖f c‖ ≤ circleAverage g c R := by
  classical
  let t (z : ℂ) := if f z = 0 then g z else Real.log ‖f z‖
  have hn : ∀ᶠ z in codiscreteWithin (closedBall c |R|), f z ≠ 0 :=
    (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall _ _).isPreconnected).resolve_left (fun h => hc (h (by simp)))
  have he : (fun z => Real.log ‖f z‖) =ᶠ[codiscreteWithin (sphere c |R|)] t := by
    filter_upwards [hn.filter_mono (codiscreteWithin_mono sphere_subset_closedBall)]
      with z hz
    simp [t,hz]
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) c R :=
    (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  apply (metric_jensen hf hc hR).trans
  rw [circleAverage_congr_codiscreteWithin he hR.ne']
  refine circleAverage_mono (hi.congr_codiscreteWithin he) hg ?_
  intro z hz
  by_cases h : f z = 0
  · simp [t,h]
  · simpa [t,h] using hle z hz h

def complexValue := NormedField.toAbsoluteValue ℂ

theorem coordLog_submean {p : ℂ → I → ℂ} (hp : ∀ i,
    AnalyticOnNhd ℂ (fun z => p z i) (closedBall c |R|)) (hR : 0 < R)
    (hn : ∀ z ∈ closedBall c |R|, p z ≠ 0) :
    coordLog complexValue (p c) ≤ circleAverage (fun z => coordLog complexValue (p z)) c R := by
  have hc := hn c (by simp)
  have : Nonempty I := (Function.ne_iff.mp hc).nonempty
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun j => complexValue (p c j))
  have hpos : 0 < complexValue (p c i) := hi.symm ▸ (coordNorm_pos complexValue hc)
  have hlog : coordLog complexValue (p c) = Real.log ‖p c i‖ := congrArg Real.log hi.symm
  rw [hlog]
  apply metric_log_submean (hp i) (complexValue.pos_iff.mp hpos) hR
  · have h : ContinuousOn p (closedBall c |R|) :=
      continuousOn_pi.mpr fun j => (hp j).continuousOn
    have h' : ContinuousOn (fun z => coordLog complexValue (p z)) (closedBall c |R|) :=
      ((coordNorm_continuous complexValue continuous_norm).comp_continuousOn h).log
        (fun z hz => (coordNorm_pos _ (hn z hz)).ne')
    exact ContinuousOn.circleIntegrable hR.le (h'.mono
      (by rw [abs_of_pos hR]; exact sphere_subset_closedBall))
  · intro z _ hz
    exact Real.log_le_log (norm_pos_iff.mpr hz) (Finite.le_ciSup_of_le i le_rfl)

end
end Bogomolov
