import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical pairing of bounded piecewise linear radial metrics.
Real coordinates are logarithms of the modulus on the affine chart. -/
namespace Bogomolov
open MeasureTheory Set Finset
noncomputable section

def ramp (t x : ℝ) : ℝ := max t x - max 0 x

def rampSlope (t x : ℝ) : ℝ :=
  (Ioc t 0).indicator 1 x - (Ioc 0 t).indicator 1 x

theorem ramp_zero (t : ℝ) : ramp t 0 = max t 0 := by simp [ramp]

theorem rampSlope_mul (t s : ℝ) :
    (fun x => rampSlope t x * rampSlope s x) =
      fun x => (Ioc (max t s) 0).indicator 1 x + (Ioc 0 (min t s)).indicator 1 x := by
  funext x
  simp only [rampSlope,indicator,Set.mem_Ioc,max_lt_iff,le_min_iff,Pi.one_apply]
  grind

theorem arith_interval_integrable (a b : ℝ) :
    Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_Ioc]; finiteness)).integrable_indicator
    measurableSet_Ioc

theorem rampSlope_integrable (t s : ℝ) :
    Integrable (fun x => rampSlope t x * rampSlope s x) volume := by
  rw [rampSlope_mul]
  exact (arith_interval_integrable _ _).add (arith_interval_integrable _ _)

theorem rampSlope_integral (t s : ℝ) :
    (∫ x, rampSlope t x * rampSlope s x) = ramp t 0 - ramp t s := by
  rw [rampSlope_mul,integral_add (arith_interval_integrable _ _) (arith_interval_integrable _ _),
    integral_indicator_one measurableSet_Ioc,integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc,Real.volume_real_Ioc,ramp_zero,ramp]
  grind

structure RadialMetric (J : Type*) where
  constant : ℝ
  knot : J → ℝ
  coeff : J → ℝ

variable {J L : Type*} [Fintype J] [Fintype L]
    (M : RadialMetric J) (N : RadialMetric L)

def RadialMetric.potential (x : ℝ) := M.constant + ∑ i, M.coeff i * ramp (M.knot i) x

def RadialMetric.slope (x : ℝ) := ∑ i, M.coeff i * rampSlope (M.knot i) x

def RadialMetric.pair : ℝ :=
  ∑ j, N.coeff j * (M.potential (N.knot j) - M.potential 0)

theorem RadialMetric.pair_eq :
    M.pair N = ∑ i, ∑ j, M.coeff i * N.coeff j *
      (ramp (M.knot i) (N.knot j) - ramp (M.knot i) 0) := by
  unfold pair potential
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem RadialMetric.slope_product :
    (fun x => M.slope x * N.slope x) =
      fun x => ∑ i, ∑ j, (M.coeff i * N.coeff j) *
        (rampSlope (M.knot i) x * rampSlope (N.knot j) x) := by
  funext x
  rw [slope,slope,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem RadialMetric.slope_integrable :
    Integrable (fun x => M.slope x * N.slope x) volume := by
  rw [M.slope_product N]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (rampSlope_integrable _ _).const_mul _

theorem RadialMetric.pair_integral : M.pair N = -∫ x, M.slope x * N.slope x := by
  rw [M.pair_eq N,M.slope_product N,
    integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
      (rampSlope_integrable _ _).const_mul _),← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => (rampSlope_integrable _ _).const_mul _),
    ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,rampSlope_integral]
  ring

theorem RadialMetric.pair_symm : M.pair N = N.pair M := by
  rw [M.pair_integral,N.pair_integral]
  simp only [mul_comm (M.slope _)]

theorem RadialMetric.index : M.pair M ≤ 0 := by
  rw [M.pair_integral]
  exact neg_nonpos.mpr (integral_nonneg fun _ => mul_self_nonneg _)

end
end Bogomolov
