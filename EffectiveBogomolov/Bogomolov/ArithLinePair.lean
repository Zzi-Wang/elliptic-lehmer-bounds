import Bogomolov.ArithLineGreen
import Bogomolov.ArithDirichlet

/-! Arithmetic intersections on the projective line with split support
and bounded toric piecewise linear changes of metric. The local recursion
first evaluates the second Green function on the first divisor, then
integrates the first Green function against the second curvature. -/
namespace Bogomolov
open Filter Finset NumberField
noncomputable section

variable {I J U V K : Type*} [Field K] [NumberField K]

def RadialMetric.trivial (J : Type*) : RadialMetric J :=
  ⟨0,fun _ => 0,fun _ => 0⟩

structure LineDivisor (K I J : Type*) [Field K] [NumberField K] where
  point : I → Option K
  coeff : I → ℝ
  metric : AbsoluteValue K ℝ → RadialMetric J
  model [Fintype J] : ∀ᶠ v : FinitePlace K in cofinite, (metric v.val).potential = 0

variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (D : LineDivisor K I J) (E : LineDivisor K U V) (v : AbsoluteValue K ℝ)

def RadialMetric.atPoint (M : RadialMetric J) (p : Option K) :=
  M.constant + ∑ j, M.coeff j * (lineModulus v p (M.knot j) - lineModulus v p 0)

omit [NumberField K] in
theorem RadialMetric.cancellation (M : RadialMetric J) (p : Option K) :
    M.atPoint v p + ∑ j, M.coeff j * lineGreenMean v p (M.knot j) = M.potential 0 := by
  rw [atPoint,potential,add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [lineGreenMean,ramp_zero];ring

def LineDivisor.degree := ∑ i, D.coeff i

def LineDivisor.atPoint (p : Option K) :=
  (∑ i, D.coeff i * lineGreen v (D.point i) p) + (D.metric v).atPoint v p

def LineDivisor.atRadius (t : ℝ) :=
  (∑ i, D.coeff i * lineGreenMean v (D.point i) t) + (D.metric v).potential t

def LineDivisor.localPair :=
  (∑ i, D.coeff i * E.atPoint v (D.point i)) +
    E.degree * D.atRadius v 0 +
    ∑ j, (E.metric v).coeff j * (D.atRadius v ((E.metric v).knot j) - D.atRadius v 0)

def LineDivisor.horizontalPair :=
  ∑ i, ∑ l, (D.coeff i * E.coeff l) * lineGreen v (E.point l) (D.point i)

theorem LineDivisor.radius_zero : D.atRadius v 0 = (D.metric v).potential 0 := by
  simp [atRadius,lineGreenMean_zero]

omit [Fintype U] in
theorem LineDivisor.curvature_term :
    (∑ j, (E.metric v).coeff j * (D.atRadius v ((E.metric v).knot j) - D.atRadius v 0)) =
      (D.metric v).pair (E.metric v) +
        ∑ i, D.coeff i * ((E.metric v).potential 0 - (E.metric v).atPoint v (D.point i)) := by
  have he (i : I) := (E.metric v).cancellation v (D.point i)
  have hc (i : I) : (E.metric v).potential 0 - (E.metric v).atPoint v (D.point i) =
      ∑ j, (E.metric v).coeff j * lineGreenMean v (D.point i) ((E.metric v).knot j) := by
    rw [← he,add_sub_cancel_left]
  simp_rw [hc,mul_sum]
  rw [sum_comm (γ := I) (α := V),RadialMetric.pair,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [D.radius_zero,atRadius,add_sub_assoc,mul_add,mul_sum,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

omit [Fintype J] in
theorem LineDivisor.horizontal_term :
    (∑ i, D.coeff i * E.atPoint v (D.point i)) =
      D.horizontalPair E v + ∑ i, D.coeff i * (E.metric v).atPoint v (D.point i) := by
  rw [horizontalPair,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [atPoint,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem LineDivisor.local_formula :
    D.localPair E v =
      D.horizontalPair E v + D.degree * (E.metric v).potential 0 +
        E.degree * (D.metric v).potential 0 + (D.metric v).pair (E.metric v) := by
  rw [localPair,D.horizontal_term E v,D.curvature_term E v,D.radius_zero]
  simp only [degree,mul_sub,sum_sub_distrib,sum_mul]
  ring


omit [Fintype I] in
theorem LineDivisor.potential_support :
    finiteLocalSupport (fun w => (D.metric w).potential 0) := by
  unfold finiteLocalSupport
  filter_upwards [D.model] with w hw
  simp [hw]

omit [Fintype I] [Fintype U] in
theorem LineDivisor.pair_support :
    finiteLocalSupport (fun w => (D.metric w).pair (E.metric w)) := by
  unfold finiteLocalSupport
  filter_upwards [D.model] with w hw
  simp [RadialMetric.pair,hw]

omit [Fintype J] [Fintype V] in
theorem LineDivisor.horizontal_support :
    finiteLocalSupport (fun w => D.horizontalPair E w) := by
  have he : ∀ᶠ w : FinitePlace K in cofinite, ∀ i l, lineGreen w.val (E.point l) (D.point i) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => lineGreen_support _ _
  unfold finiteLocalSupport
  filter_upwards [he] with w hw
  simp [horizontalPair,hw]

theorem LineDivisor.local_support :
    finiteLocalSupport (fun w => D.localPair E w) := by
  simp_rw [D.local_formula E]
  exact (((D.horizontal_support E).add (E.potential_support.mul D.degree)).add
    (D.potential_support.mul E.degree)).add (D.pair_support E)

end
end Bogomolov
