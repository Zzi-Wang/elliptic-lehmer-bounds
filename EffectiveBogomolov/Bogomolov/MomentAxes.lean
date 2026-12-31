import Bogomolov.GramBound
import Bogomolov.MetricMoment

/-! Traces of the weighted tangent moments against spectral projections. -/

open Set Module LinearMap MeasureTheory Topology Filter
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)

def momentAxis (R : Module.End ℝ E) (B : Finset ι) :=
  ∑ j ∈ B, ⟪b j,R (b j)⟫

def momentBand (Q : Module.End ℝ E) (A B : Finset ι) :=
  ∑ i ∈ A, ∑ j ∈ B, ⟪b i,Q (b j)⟫^2

omit [FiniteDimensional ℝ E] in
theorem trace_axis (P : Module.End ℝ E) (i : ι) :
    trace ℝ E (P * axisEnd b i) = ⟪b i,P (b i)⟫ := by
  classical
  rw [trace_eq_sum_inner _ b,Finset.sum_eq_single i]
  · rw [mul_apply_eq_comp,axisEnd_apply,ite_eq_left rfl]
  · intro j _ h
    rw [mul_apply_eq_comp,axisEnd_apply,ite_eq_right h,map_zero,inner_zero_right]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [FiniteDimensional ℝ E] in
theorem axis_inner_apply (i : ι) (x : E) : axisEnd b i x = ⟪b i,x⟫ • b i := by
  change b.toBasis.repr x i • b i = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem trace_axes_pair {Q : Module.End ℝ E} (hQ : Q.IsSymmetric) (i j : ι) :
    trace ℝ E (Q * axisEnd b i * Q * axisEnd b j) = ⟪b i,Q (b j)⟫^2 := by
  rw [trace_axis,mul_apply_eq_comp,mul_apply_eq_comp,axis_inner_apply,map_smul,
    real_inner_smul_right,← hQ (b j) (b i),real_inner_comm (b i),sq]

theorem moment_trace_gram {Q U V : Module.End ℝ E} {f g : ι → ℝ}
    (hQ : Q.IsSymmetric) (hu : ∀ i, U (b i) = f i • b i)
    (hv : ∀ i, V (b i) = g i • b i) :
    trace ℝ E (Q * polarizationGram U * Q * polarizationGram V) =
      ∑ i, ∑ j, f i ^ 2 * g j ^ 2 * ⟪b i,Q (b j)⟫^2 := by
  rw [gram_axes b U f hu,gram_axes b V g hv]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,map_sum,
    map_smul,smul_eq_mul,trace_axes_pair b hQ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end
end Bogomolov
