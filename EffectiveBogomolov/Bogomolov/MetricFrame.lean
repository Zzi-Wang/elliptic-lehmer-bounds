import Bogomolov.MetricModelVariation
import Bogomolov.ComplexPlanes

/-! The actual rotation matrices in the varying tangent frames. The
invariance of the planes under the ambient complex structure is needed
only almost everywhere. No global continuous choice of frames is used. -/

open MeasureTheory Matrix Real NumberField
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E)

def TorusSample.frameRotation (x : X) : Matrix κ κ ℝ :=
  Matrix.of fun i j => ⟪J (M.T x j),M.T x i⟫

theorem TorusSample.frameRotation_apply {x : X} (ho : Orthonormal ℝ (M.T x))
    (hp : ∀ z ∈ M.plane x, J z ∈ M.plane x) (i : κ) :
    ∑ k, M.frameRotation J x k i • M.T x k = J (M.T x i) := by
  change M.tangentProjection (J (M.T x i)) x = _
  rw [← M.projection_on_plane ho]
  exact Submodule.starProjection_eq_self_iff.mpr (hp _ (Submodule.subset_span
    (Set.mem_range_self i)))

variable [DecidableEq κ]

theorem TorusSample.frameRotation_orthogonal (hp : M.complexPlanes J) :
    ∀ᵐ x ∂M.ρ, M.frameRotation J x * (M.frameRotation J x)ᵀ = 1 := by
  filter_upwards [M.ortho,hp] with x ho hx
  rw [mul_eq_one_comm]
  ext i j
  have h := congrArg (fun z => ⟪J (M.T x i),z⟫) (M.frameRotation_apply J ho hx j)
  simp only [inner_sum,real_inner_smul_right,J.inner_map_map,orthonormal_iff_ite.mp ho] at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans h

theorem TorusSample.frameRotation_sq (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J) :
    ∀ᵐ x ∂M.ρ, M.frameRotation J x * M.frameRotation J x = -1 := by
  filter_upwards [M.ortho,hp] with x ho hx
  ext i j
  have h := congrArg (fun z => ⟪J z,M.T x i⟫) (M.frameRotation_apply J ho hx j)
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hJ,inner_neg_left,
    orthonormal_iff_ite.mp ho] at h
  rw [Matrix.mul_apply,Matrix.neg_apply,Matrix.one_apply]
  simp only [eq_comm (a := i) (b := j)]
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans h

theorem TorusSample.verticalDdc_energy_ae (hp : M.complexPlanes J)
    {f : E → ℝ} (hf : Trig M.periods f) (B : Finset ι) (D r : ℝ) :
    -M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) f f) (M.diagonalBlock B) =
      D^2/(4*π*r^2) * verticalIntegral M B f := by
  rw [← M.verticalLocal_energy D r B hf]
  unfold verticalLocal
  apply congrArg (fun t : ℝ => -(D^2/r^2 * t))
  apply integral_congr_ae
  have h := M.frameRotation_orthogonal J hp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
  exact congrArg (fun t => M.verticalWeight f f z.1 z.2 * t)
    (complexPart_slot _ _ hx hy (M.verticalHessian f f z.1 z.2)
      (M.rowBlock B z.1 z.1) (M.rowBlock B z.2 z.2))

variable {K : Type*} [Field K] [NumberField K]
    (N : InfinitePlace K → TorusSample E X ι κ)
    (R : InfinitePlace K → E ≃ₗᵢ[ℝ] E)
    (F : InfinitePlace K → E → ℝ)

theorem archVertical_ddc (hp : ∀ v, (N v).complexPlanes (R v))
    (hf : ∀ v, Trig (N v).periods (F v)) (B : Finset ι) (D r : ℝ) :
    -archVertical N D r F
      (fun v => (N v).verticalDdc ((N v).frameRotation (R v)) (F v) (F v))
      (fun v => (N v).diagonalBlock B) =
      D^2/(4*π*r^2) * ∑ v, archWeight v * verticalIntegral (N v) B (F v) := by
  unfold archVertical archMean
  simp only [TorusSample.verticalLog_eq,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_neg,(N v).verticalDdc_energy_ae (R v) (hp v) (hf v) B D r,mul_left_comm]

end
end Bogomolov
