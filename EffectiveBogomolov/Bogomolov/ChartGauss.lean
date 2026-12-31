import Bogomolov.ChartStretch
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory Set Real Matrix
open scoped ENNReal ComplexConjugate
namespace Bogomolov
noncomputable section
variable {I : Type*} [Fintype I]

def tilt (z : I → ℂ) := (grow (fun i => conj (z i))).restrictScalars ℝ

theorem tilt_det (z : I → ℂ) : (tilt z).det = chartRadius z ^ 2 := by
  rw [tilt,LinearMap.det_restrictScalars,grow_det,conj_radius]
  change Algebra.norm ℝ (algebraMap ℝ ℂ (chartRadius z)) = _
  rw [Algebra.norm_algebraMap,Complex.finrank_real_complex]

theorem tilt_map (z : I → ℂ) :
    Measure.map (tilt z) volume =
      ENNReal.ofReal ((chartRadius z ^ 2)⁻¹) • volume := by
  have h : 0 < (tilt z).det := by rw [tilt_det]; exact sq_pos_of_pos (chartRadius_pos z)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h.ne',abs_of_pos (inv_pos.mpr h),tilt_det]

def chartWeight (z x : I → ℂ) := productWeight x * gaussWeight π (x ⬝ᵥ z)

theorem chartWeight_pos (z x : I → ℂ) : 0 < chartWeight z x :=
  mul_pos (productWeight_pos x) (Real.exp_pos _)

def chartMoment (z u v x : I → ℂ) :=
  (chartWeight z x : ℂ) * conj (x ⬝ᵥ u) * (x ⬝ᵥ v)

theorem chartMoment_eq (z u v : I → ℂ) :
    chartMoment z u v = lineMoment (shrink z u) (shrink z v) ∘ tilt z := by
  funext x
  change _ = lineMoment _ _ (grow (fun i => conj (z i)) x)
  rw [chartMoment,lineMoment,stretch_weight,stretch_dot,stretch_dot,stretch_cancel,stretch_cancel]
  rfl

theorem tilt_integrable (z u v : I → ℂ) :
    Integrable (lineMoment u v) (Measure.map (tilt z) volume) := by
  rw [tilt_map]
  exact (lineMoment_int u v).smul_measure ENNReal.ofReal_ne_top

theorem chartMoment_int (z u v : I → ℂ) : Integrable (chartMoment z u v) := by
  rw [chartMoment_eq]
  exact (tilt_integrable z _ _).comp_measurable (tilt z).continuous_of_finiteDimensional.measurable

/-- Hermitian density of c₁(O(1)) with the Fubini–Study metric
in the affine chart [1:z], evaluated on two vectors. -/
def fsPair (z u v : I → ℂ) : ℂ :=
  ((chartRadius z : ℂ)^2)⁻¹ *
    ((hermPair u v - hermPair u z * hermPair z v / (chartRadius z:ℂ)^2) / π)

theorem chartMoment_integral (z u v : I → ℂ) :
    (∫ x, chartMoment z u v x) = fsPair z u v := by
  rw [chartMoment_eq]
  simp only [Function.comp_apply]
  rw [← integral_map (tilt z).continuous_of_finiteDimensional.measurable.aemeasurable
    (tilt_integrable z _ _).aestronglyMeasurable, tilt_map, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),Complex.real_smul,
    lineMoment_integral,shrink_pair,Complex.ofReal_inv,Complex.ofReal_pow]
  rfl

end
end Bogomolov

