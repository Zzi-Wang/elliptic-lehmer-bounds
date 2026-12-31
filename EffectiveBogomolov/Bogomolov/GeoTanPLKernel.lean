import Bogomolov.GeoTanSectionMean

/-! The cross-sectional moment of the primitive of the radial test.
The sharp factor 1/(d+1) results from the volume of its level sets. -/
namespace Bogomolov
open Set Filter Metric MeasureTheory Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {κ : Measure E} {c s C : ℝ} {d : ℕ}

theorem geoPrimitive_layer (hc : c < 1) {r : ℝ} (hr : 0 ≤ r) :
    geoPrimitive c r ≤ ∫ t in Ioc (0:ℝ) 1, (Ioi r).indicator (1 : ℝ → ℝ) t := by
  rw [integral_indicator_one measurableSet_Ioi,Measure.real_def,
    Measure.restrict_apply measurableSet_Ioi,
    show Ioi r ∩ Ioc 0 1 = Ioc r 1 from Set.ext fun _ =>
      ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.trans_lt h.1,h.2⟩⟩,
    ← Measure.real_def,Real.volume_real_Ioc]
  rcases le_total 1 r with h|h
  · rw [geoPrimitive_zero hc h]
    exact le_max_right _ _
  have h₁ := (cutoff_smooth c).continuous
  refine le_trans ?_ (le_max_left _ _)
  refine (intervalIntegral.integral_mono_on h (h₁.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (g := fun _ => 1)
    (fun _ _ => Real.smoothTransition.le_one _)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]

theorem geoPrimitive_moment [IsFiniteMeasure κ] (y : E) (hc : c < 1) (hs : 0 < s)
    (h : ∀ r : ℝ, 0 < r → s*r^2 ≤ 1 → κ.real (ball y r) ≤ C * planeBall d r) :
    (∫ z, geoRadialPrimitive z c s y ∂κ) ≤ C * (Real.pi^d / (d+1).factorial) / s^d := by
  let f := fun (z : E) (t : ℝ) => (Ioi (s * ‖y-z‖^2)).indicator (1 : ℝ → ℝ) t
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hf : Integrable (Function.uncurry f) (κ.prod ν) := by
    let T := {p : E × ℝ | s * ‖y - p.1‖^2 < p.2}
    have ht : MeasurableSet T := measurableSet_lt (by fun_prop) measurable_snd
    have he : Function.uncurry f = T.indicator (1 : E × ℝ → ℝ) := by
      ext p
      simp only [Function.uncurry,f,T,indicator,mem_Ioi,Pi.one_apply,mem_ofPred_eq]
    rw [he]
    exact (integrable_const _).indicator ht
  have h₀ (z : E) : 0 ≤ geoRadialPrimitive z c s y :=
    (geoPrimitive_bounds hc (mul_nonneg hs.le (sq_nonneg _))).1
  have h₁ := integral_mono_of_nonneg (ae_of_all κ h₀) hf.integral_prod_left
    (ae_of_all κ fun z => geoPrimitive_layer hc (mul_nonneg hs.le (sq_nonneg ‖y-z‖)))
  change _ ≤ ∫ z, ∫ t, f z t ∂ν ∂κ at h₁
  rw [integral_integral_swap hf] at h₁
  let B := C * (Real.pi^d / d.factorial) / s^d
  have hi : Integrable (fun t => B*t^d) ν :=
    (show Continuous (fun t : ℝ => B*t^d) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine h₁.trans ((integral_mono_ae hf.integral_prod_right hi ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change t ∈ Ioc (0:ℝ) 1 at ht
    have ht' := div_pos ht.1 hs
    have he : (fun z => f z t) = (ball y (Real.sqrt (t/s))).indicator (1 : E → ℝ) := by
      funext z
      simp only [f,indicator,Pi.one_apply,mem_Ioi,mem_ball,dist_comm z,dist_eq_norm,
        Real.lt_sqrt (norm_nonneg _),lt_div_iff₀ hs,mul_comm s]
    change (∫ z, f z t ∂κ) ≤ B*t^d
    rw [he,integral_indicator_one measurableSet_ball]
    refine (h _ (Real.sqrt_pos.2 ht') (by rw [Real.sq_sqrt ht'.le,mul_div_cancel₀ _ hs.ne']; exact ht.2)).trans_eq ?_
    rw [planeBall,pow_mul,Real.sq_sqrt ht'.le,div_pow]
    unfold B
    ring
  · change (∫ t in Ioc (0:ℝ) 1, B*t^d) = _
    rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
      integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ]
    unfold B
    push_cast
    field_simp

end
end Bogomolov