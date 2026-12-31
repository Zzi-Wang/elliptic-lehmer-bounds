import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Polarization and nondegeneracy of the trace pairing on real
endomorphisms. Symmetry is required of the test operator only. -/
namespace Bogomolov
open Module LinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def geoSquareTrace (T : Module.End ℝ E) := trace ℝ E (adjoint T * T)

theorem geoSquareTrace_sum (T : Module.End ℝ E) :
    geoSquareTrace T = ∑ i, ‖T (stdOrthonormalBasis ℝ E i)‖^2 := by
  rw [geoSquareTrace,trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem geoSquareTrace_nonneg (T : Module.End ℝ E) : 0 ≤ geoSquareTrace T := by
  rw [geoSquareTrace_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem geoSquareTrace_zero {T : Module.End ℝ E} (h : geoSquareTrace T = 0) : T = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [geoSquareTrace_sum,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  have hz (i) : T (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ _)))
  apply LinearMap.ext
  intro x
  rw [← b.sum_repr x,map_sum]
  simp only [map_smul,hz,smul_zero,Finset.sum_const_zero]
  rfl

theorem geo_trace_adjoint (T : Module.End ℝ E) : trace ℝ E (adjoint T) = trace ℝ E T := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun _ _ => (adjoint_inner_right _ _ _).trans (real_inner_comm _ _)

theorem geo_adjoint_mul (S T : Module.End ℝ E) :
    adjoint (S*T) = adjoint T * adjoint S := adjoint_comp _ _

theorem geo_trace_symm_adjoint {S : Module.End ℝ E} (hs : S.IsSymmetric) (T : Module.End ℝ E) :
    trace ℝ E (S * adjoint T) = trace ℝ E (S*T) := by
  rw [← geo_trace_adjoint,geo_adjoint_mul,adjoint_adjoint,hs.adjoint_eq,trace_mul_comm]

theorem geo_trace_polarize {S : Module.End ℝ E} (hs : S.IsSymmetric) (T : Module.End ℝ E) :
    trace ℝ E (S * (adjoint (T+1) * (T+1))) =
      trace ℝ E (S * (adjoint T * T)) + 2 * trace ℝ E (S*T) + trace ℝ E S := by
  simp only [map_add,adjoint_one,add_mul,one_mul,mul_add,mul_one,geo_trace_symm_adjoint hs]
  ring

theorem geo_trace_difference {S : Module.End ℝ E} (hs : S.IsSymmetric) (T : Module.End ℝ E) :
    geoSquareTrace (T-S) =
      geoSquareTrace T - 2 * trace ℝ E (S*T) + trace ℝ E (S*S) := by
  rw [geoSquareTrace,geoSquareTrace,map_sub,hs.adjoint_eq,sub_mul,mul_sub,mul_sub,
    map_sub,map_sub,map_sub,trace_mul_comm ℝ (adjoint T) S,geo_trace_symm_adjoint hs]
  ring

theorem geo_trace_identity (T : Module.End ℝ E) :
    geoSquareTrace (T+1) = geoSquareTrace T + 2 * trace ℝ E T + trace ℝ E 1 := by
  have h : (1 : Module.End ℝ E).IsSymmetric := fun _ _ => rfl
  simpa only [one_mul,geoSquareTrace] using geo_trace_polarize h T

end
end Bogomolov