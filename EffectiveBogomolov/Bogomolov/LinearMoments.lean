import Bogomolov.ComplexMoments
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Norm.Transitivity

/-! Gaussian integration of linear forms, in complex coordinates. -/
namespace Bogomolov
open MeasureTheory Real Set Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

def lineMoment (u v z : I → ℂ) :=
  (productWeight z : ℂ) * conj (z ⬝ᵥ u) * (z ⬝ᵥ v)

theorem lineMoment_sum (u v z : I → ℂ) :
    lineMoment u v z = ∑ i, ∑ j,
      (conj (u i) * v j) * ((productWeight z : ℂ) * conj (z i) * z j) := by
  rw [lineMoment,dotProduct,dotProduct,map_sum,mul_assoc,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

theorem lineMoment_int (u v : I → ℂ) : Integrable (lineMoment u v) := by
  classical
  rw [show lineMoment u v = _ from funext (lineMoment_sum u v)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (weightPair_integrable i j).const_mul _

def hermPair (u v : I → ℂ) : ℂ := ∑ i, conj (u i) * v i

theorem lineMoment_integral (u v : I → ℂ) :
    (∫ z, lineMoment u v z) = hermPair u v / π := by
  classical
  have h (i j : I) := (weightPair_integrable i j).const_mul (conj (u i) * v j)
  simp_rw [lineMoment_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j)),
    hermPair,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j),Finset.sum_eq_single i]
  · rw [integral_const_mul,weightPair_integral,ite_eq_left rfl,div_eq_mul_inv]
  · intro j _ hji
    rw [integral_const_mul,weightPair_integral,ite_eq_right (Ne.symm hji),mul_zero]
  · simp

theorem hermPair_self (z : I → ℂ) : hermPair z z = ((∑ i, ‖z i‖^2 : ℝ):ℂ) := by
  rw [hermPair,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem hermPair_star (u v : I → ℂ) : conj (hermPair u v) = hermPair v u := by
  simp [hermPair,mul_comm]

end
end Bogomolov
