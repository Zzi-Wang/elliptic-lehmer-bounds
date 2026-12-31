import Bogomolov.PeriodTest
import Bogomolov.SpectralPolynomial
import Bogomolov.SpectralBlock

/-! Real spectral multipliers of a self-adjoint operator. Within an
eigenspace the scalar weights only enter through their sum. -/
namespace Bogomolov
open Module Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OrthonormalBasis ι ℝ E)

def axisEnd (j : ι) : Module.End ℝ E :=
  (e.toBasis.coord j).smulRight (e j)

open scoped Classical in
omit [FiniteDimensional ℝ E] in
theorem axisEnd_apply (i j : ι) :
    axisEnd e j (e i) = if i = j then e i else 0 := by
  classical
  change (e.toBasis.repr (e.toBasis i) j) • e j = _
  rw [e.toBasis.repr_self,Finsupp.single_apply]
  split
  · rename_i h
    rw [h,one_smul,ite_eq_left rfl]
  · rename_i h
    rw [zero_smul,ite_eq_right (Ne.symm h)]

theorem gram_axes (T : Module.End ℝ E) (μ : ι → ℝ)
    (ht : ∀ i, T (e i) = μ i • e i) :
    polarizationGram T = ∑ i, (μ i)^2 • axisEnd e i := by
  classical
  apply e.toBasis.ext
  intro i
  change polarizationGram T (e i) = (∑ j, (μ j)^2 • axisEnd e j : Module.End ℝ E) (e i)
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply,axisEnd_apply,ite_eq_left rfl]
    apply e.repr.injective
    ext j
    rw [e.repr_apply_apply,e.repr_apply_apply,polarizationGram_inner,ht,ht,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
    split
    · rename_i h
      subst j
      ring
    · ring
  · intro j _ h
    rw [LinearMap.smul_apply,axisEnd_apply,ite_eq_right (Ne.symm h),smul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem gram_eval (L : Module.End ℝ E →ₗ[ℝ] ℝ) (T : Module.End ℝ E) (μ : ι → ℝ)
    (ht : ∀ i, T (e i) = μ i • e i) :
    L (polarizationGram T) = ∑ i, (μ i)^2 * L (axisEnd e i) := by
  rw [gram_axes e T μ ht,map_sum]
  exact Finset.sum_congr rfl fun i _ => L.map_smul _ _

end
end Bogomolov

