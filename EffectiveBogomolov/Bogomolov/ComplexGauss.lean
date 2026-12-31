import Bogomolov.Andreief
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Complex Gaussian with density exp(-π ‖z‖²). -/
namespace Bogomolov
open MeasureTheory Real Set Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section

def gaussWeight (b : ℝ) (z : ℂ) := Real.exp (-b * ‖z‖^2)

theorem gaussWeight_integral {b : ℝ} (hb : 0 < b) :
    (∫ z, gaussWeight b z) = π/b := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hb
  rw [Complex.finrank_real_complex] at h
  rw [Nat.cast_ofNat,div_self (two_ne_zero : (2:ℝ) ≠ 0),Real.rpow_one] at h
  exact h

theorem gaussWeight_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (gaussWeight b) := by
  by_contra h
  exact (div_pos Real.pi_pos hb).ne' ((gaussWeight_integral hb).symm.trans (integral_undef h))

theorem gaussWeight_mass : (∫ z, gaussWeight π z) = 1 := by
  rw [gaussWeight_integral Real.pi_pos,div_self Real.pi_ne_zero]

theorem gaussWeight_secant (h : ℝ) (z : ℂ) :
    h * (gaussWeight π z * ‖z‖^2) ≤ gaussWeight (π-h) z - gaussWeight π z := by
  unfold gaussWeight
  rw [show -(π-h)*‖z‖^2 = -π * ‖z‖^2 + h*‖z‖^2 by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h*‖z‖^2))
    (Real.exp_pos (-π*‖z‖^2)).le]

theorem gaussWeight_int_sq : Integrable (fun z => gaussWeight π z * ‖z‖^2) := by
  have h : 0 < π/2 := by positivity
  have he := ((gaussWeight_integrable (show 0 < π-π/2 by linarith)).sub
    (gaussWeight_integrable Real.pi_pos)).div_const (π/2)
  refine he.mono' (by unfold gaussWeight; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ gaussWeight π z from (Real.exp_pos _).le) (sq_nonneg _))]
  exact (le_div_iff₀ h).mpr ((mul_comm _ _).le.trans (gaussWeight_secant _ z))

theorem gaussWeight_secant_integral {h : ℝ} (hπ : 0 < π-h) :
    h * (∫ z, gaussWeight π z * ‖z‖^2) ≤ h / (π-h) := by
  have he := integral_mono (gaussWeight_int_sq.const_mul h)
    ((gaussWeight_integrable hπ).sub (gaussWeight_integrable Real.pi_pos))
    (show (fun z => h * (gaussWeight π z * ‖z‖^2)) ≤ gaussWeight (π-h) - gaussWeight π from
      gaussWeight_secant h)
  simp only [Pi.sub_apply] at he
  rw [integral_const_mul,integral_sub (gaussWeight_integrable hπ)
    (gaussWeight_integrable Real.pi_pos),gaussWeight_integral hπ,gaussWeight_mass] at he
  exact he.trans (le_of_eq (by field_simp; ring))

theorem gaussWeight_sq : (∫ z, gaussWeight π z * ‖z‖^2) = π⁻¹ := by
  have hl : Tendsto (fun h : ℝ => (π-h)⁻¹) (𝓝 0) (𝓝 π⁻¹) := by
    simpa using (show ContinuousAt (fun h : ℝ => (π-h)⁻¹) 0 from by
      fun_prop (disch := simp [Real.pi_ne_zero])).tendsto
  apply le_antisymm
  · refine ge_of_tendsto (hl.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with h hh hp
    apply le_of_mul_le_mul_left _ (show 0 < h from hh)
    rw [← div_eq_mul_inv]
    exact gaussWeight_secant_integral (sub_pos.mpr hp)
  · refine le_of_tendsto (hl.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change h < 0 at hh
    have h1 := gaussWeight_secant_integral (h := h) (by linarith [Real.pi_pos])
    rw [div_eq_mul_inv] at h1
    exact le_of_mul_le_mul_left (by rw [neg_mul,neg_mul]; exact neg_le_neg h1) (neg_pos.mpr hh)

end
end Bogomolov
