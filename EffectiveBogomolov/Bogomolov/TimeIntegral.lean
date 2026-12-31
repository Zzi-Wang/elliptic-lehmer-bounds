import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
namespace Bogomolov
noncomputable section

def kernel (x : ℝ) := x ^ (-3/4:ℝ) / Real.sqrt (1+x)

private theorem dominated {s : Set ℝ} (hs : MeasurableSet s) (hpos : ∀ x ∈ s, 0 < x)
    {f : ℝ → ℝ} (hf : IntegrableOn f s volume) (hle : ∀ x ∈ s, kernel x ≤ f x) :
    IntegrableOn kernel s volume ∧ (∫ x in s, kernel x) ≤ ∫ x in s, f x := by
  have hi : IntegrableOn kernel s volume := by
    apply Integrable.mono' hf
    · unfold kernel
      apply ContinuousOn.aestronglyMeasurable _ hs
      intro x hx
      have hx' := hpos x hx
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div
      · exact continuousAt_id.rpow_const (Or.inl hx'.ne')
      · fun_prop
      · positivity
    · filter_upwards [ae_restrict_mem hs] with x hx
      have hx' := hpos x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold kernel; positivity : 0 ≤ kernel x)]
      exact hle x hx
  exact ⟨hi, setIntegral_mono_on hi hf hs hle⟩

/-- The universal one-dimensional integral in Section 4, including integrability. -/
theorem kernel_integral :
    IntegrableOn kernel (Ioi 0) volume ∧ (∫ x in Ioi 0, kernel x) ≤ 8 := by
  have hsmall : IntegrableOn (fun x : ℝ => x ^ (-3/4:ℝ)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hlarge := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1) zero_lt_one
  obtain ⟨ha, hlo⟩ := dominated measurableSet_Ioc (fun _ hx => hx.1) hsmall (by
    intro x hx
    have hx' := hx.1
    have hw : 1 ≤ Real.sqrt (1+x) := Real.one_le_sqrt.mpr (by linarith)
    exact div_le_self (by positivity) hw)
  obtain ⟨hb, hhi⟩ := dominated (s := Ioi 1) measurableSet_Ioi
    (fun _ hx => lt_trans zero_lt_one hx) hlarge (by
      intro x hx
      have hx' : 0 < x := lt_trans zero_lt_one hx
      unfold kernel
      rw [show (-5/4:ℝ) = -3/4 - 1/2 by norm_num, Real.rpow_sub hx', ← Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt (by linarith)))
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨ha.union hb, ?_⟩
  rw [setIntegral_union hdis measurableSet_Ioi ha hb]
  apply (add_le_add hlo hhi).trans
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num)),
      integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.zero_rpow (by norm_num)]
  norm_num

/-- Changing variables after cancellation of the larger eigenvalue.
b is the smaller eigenvalue divided by the square of the initial radius. -/
theorem rescaled_kernel {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    (∫ x in Ioi (0:ℝ), (b / Real.sqrt R) * kernel (b*x)) ≤ 8 / Real.sqrt R := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi kernel 0 hb, mul_zero, smul_eq_mul]
  calc
    _ = (∫ x in Ioi (0:ℝ), kernel x) / Real.sqrt R := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right kernel_integral.2 (by positivity)

/-- The dimensionless majorant after the comparison of the two radii.
Here x = s qᵢ/R² and y = s qⱼ/R²; the qⱼ dependence drops out. -/
def twoScale (y x : ℝ) := x ^ (-3/4:ℝ) * Real.sqrt (y*x) /
    (Real.sqrt (1+x) * Real.sqrt (1+y*x))

theorem twoScale_bound {y : ℝ} (hy : 0 < y) :
    IntegrableOn (twoScale y) (Ioi 0) volume ∧
    (∫ x in Ioi 0, twoScale y x) ≤ 8 := by
  have hle (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : twoScale y x ≤ kernel x := by
    have h : 0 < x := hx
    unfold twoScale kernel
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = x ^ (-3/4:ℝ) * (Real.sqrt (1+x) * Real.sqrt (y*x)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hi : IntegrableOn (twoScale y) (Ioi 0) volume := by
    apply Integrable.mono' kernel_integral.1
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro x hx
      have h : 0 < x := hx
      apply ContinuousAt.continuousWithinAt
      exact ((continuousAt_id.rpow_const (p := (-3/4:ℝ)) (Or.inl h.ne')).mul
        (continuousAt_const.mul continuousAt_id).sqrt).div
        ((continuousAt_const.add continuousAt_id).sqrt.mul
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sqrt)
        (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h : 0 < x := hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold twoScale; positivity : 0 ≤ twoScale y x)]
      exact hle x hx
  exact ⟨hi,(setIntegral_mono_on hi kernel_integral.1 measurableSet_Ioi hle).trans
    kernel_integral.2⟩

theorem twoScale_rescaled {q r R : ℝ} (hq : 0 < q) (hr : 0 < r) (hR : 0 < R) :
    (∫ s in Ioi (0:ℝ), ((q/R^2) / Real.sqrt R) *
      twoScale (r/q) ((q/R^2)*s)) ≤ 8 / Real.sqrt R := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi (twoScale (r/q)) 0
    (show 0 < q/R^2 by positivity), mul_zero, smul_eq_mul]
  calc
    _ = (∫ x in Ioi (0:ℝ), twoScale (r/q) x) / Real.sqrt R := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (twoScale_bound (div_pos hr hq)).2 (by positivity)

def spectral (q r R s : ℝ) :=
  (q*r^2)^((1:ℝ)/4) /
    (s^((1:ℝ)/4) * Real.sqrt (R^2+s*q) * Real.sqrt (R^2+s*r))

theorem spectral_identity {q r R s : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hR : 0 < R) (hs : 0 < s) :
    spectral q r R s =
      ((q/R^2)/Real.sqrt R) * twoScale (r/q) ((q/R^2)*s) := by
  unfold spectral twoScale
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  have h4 {x : ℝ} (hx : 0 < x) : (x^((1:ℝ)/4))^4 = x := by
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have h3 {x : ℝ} (hx : 0 < x) : (x^(-3/4:ℝ))^4 = (x^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hx.le, show (-3/4:ℝ)*(↑(4:ℕ):ℝ) = -↑(3:ℕ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast]
  have hs4 {x : ℝ} (hx : 0 < x) : (Real.sqrt x)^4 = x^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hx.le]
  simp only [div_pow, mul_pow]
  rw [h4 (by positivity), h4 hs, hs4 (by positivity), hs4 (by positivity),
      hs4 hR, h3 (by positivity), hs4 (by positivity), hs4 (by positivity), hs4 (by positivity)]
  field_simp

theorem spectral_integrable {q r R : ℝ} (hq : 0 < q) (hr : 0 < r) (hR : 0 < R) :
    IntegrableOn (spectral q r R) (Ioi 0) volume := by
  have h : IntegrableOn (fun s => twoScale (r/q) ((q/R^2)*s)) (Ioi 0) volume := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ (by positivity : 0 < q/R^2), mul_zero]
    exact (twoScale_bound (div_pos hr hq)).1
  apply (Integrable.const_mul h ((q/R^2)/Real.sqrt R)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (spectral_identity hq hr hR hs).symm

theorem spectral_integral {q r R : ℝ} (hq : 0 < q) (hr : 0 < r) (hR : 0 < R) :
    (∫ s in Ioi (0:ℝ), spectral q r R s) ≤ 8 / Real.sqrt R := by
  apply le_trans _ (twoScale_rescaled hq hr hR)
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ hs => spectral_identity hq hr hR hs

end
end Bogomolov
