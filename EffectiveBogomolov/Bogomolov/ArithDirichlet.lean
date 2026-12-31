import Bogomolov.ArithRadial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The signed sum over knots is the negative Dirichlet integral of the
actual derivatives. Equality is equivalent to a constant potential. -/
namespace Bogomolov
open MeasureTheory Filter Set
noncomputable section

theorem ramp_derivative {x t : ℝ} (hx : x ≠ 0) (ht : x ≠ t) :
    HasDerivAt (ramp t) (rampSlope t x) x := by
  have h (s : ℝ) (hs : x ≠ s) :
      HasDerivAt (fun y => max s y) (if s < x then 1 else 0) x := by
    rcases hs.lt_or_gt with h|h
    · rw [ite_eq_right h.not_gt]
      apply (hasDerivAt_const x s).congr_of_eventuallyEq
      exact (eventually_lt_nhds h).mono fun _ h' => max_eq_left h'.le
    · rw [ite_eq_left h]
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      exact (eventually_gt_nhds h).mono fun _ h' => max_eq_right h'.le
  have he : rampSlope t x = (if t < x then 1 else 0 : ℝ) -
      (if 0 < x then 1 else 0 : ℝ) := by
    simp only [rampSlope,indicator,Set.mem_Ioc,Pi.one_apply]
    grind
  rw [he]
  exact (h t ht).fun_sub (h 0 hx)

variable {J L : Type*} [Fintype J] [Fintype L]
    (M : RadialMetric J) (N : RadialMetric L)

theorem RadialMetric.derivative_ae :
    deriv M.potential =ᵐ[volume] M.slope := by
  have h (a : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
    rw [ae_iff]
    simp
  have ha : ∀ᵐ x : ℝ ∂volume, ∀ i, x ≠ M.knot i := ae_all_iff.mpr fun _ => h _
  filter_upwards [h 0,ha] with x hx h'
  have he : HasDerivAt M.potential (M.slope x) x := by
    apply HasDerivAt.const_add
    exact HasDerivAt.fun_sum (A := fun i y => M.coeff i * ramp (M.knot i) y)
      (A' := fun i => M.coeff i * rampSlope (M.knot i) x)
      (fun i _ => (ramp_derivative hx (h' i)).const_mul _)
  exact he.deriv

theorem RadialMetric.dirichlet :
    M.pair N = -∫ x, deriv M.potential x * deriv N.potential x := by
  rw [M.pair_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [M.derivative_ae,N.derivative_ae] with x hm hn
  rw [hm,hn]

theorem RadialMetric.index_eq :
    M.pair M = 0 ↔ ∀ x, M.potential x = M.potential 0 := by
  constructor
  · intro h x
    rw [M.pair_integral,neg_eq_zero] at h
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all volume (fun y => mul_self_nonneg (M.slope y))) (M.slope_integrable M)).mp h
    let N : RadialMetric Unit := ⟨0,fun _ => x,fun _ => 1⟩
    have he : M.pair N = 0 := by
      rw [M.pair_integral,neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with y hy
      change M.slope y * M.slope y = 0 at hy
      rw [mul_self_eq_zero] at hy
      rw [hy,zero_mul]
      rfl
    simpa [pair,N,sub_eq_zero] using he
  · intro h
    exact Finset.sum_eq_zero fun _ _ => by rw [h,sub_self,mul_zero]

end
end Bogomolov
