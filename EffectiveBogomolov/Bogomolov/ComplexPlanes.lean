import Bogomolov.MeanProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The averaged orthogonal projection is complex-linear if the
measurable family of tangent planes is complex almost everywhere. -/
namespace Bogomolov
open MeasureTheory Module Submodule
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ)

def TorusSample.plane (x : X) := Submodule.span ℝ (Set.range (M.T x))

theorem TorusSample.projection_on_plane {x : X} (h : Orthonormal ℝ (M.T x)) (u : E) :
    (M.plane x).starProjection u = M.tangentProjection u x := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · suffices hsub : M.plane x ≤
        LinearMap.ker (innerSL ℝ (u - M.tangentProjection u x)).toLinearMap from
      fun w hw => LinearMap.mem_ker.mp (hsub hw)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪u - M.tangentProjection u x,M.T x k⟫ = 0
    simp [tangentProjection,inner_sub_left,sum_inner,real_inner_smul_left,
      orthonormal_iff_ite.mp h]

variable (J : E ≃ₗᵢ[ℝ] E)

def TorusSample.complexPlanes : Prop :=
  ∀ᵐ x ∂M.ρ, ∀ z ∈ M.plane x, J z ∈ M.plane x

omit [MeasurableSpace E] [BorelSpace E] in
theorem projection_complex (W : Submodule ℝ E) (hJ : ∀ z, J (J z) = -z)
    (h : ∀ z ∈ W, J z ∈ W) (u : E) :
    W.starProjection (J u) = J (W.starProjection u) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h _ (W.starProjection_apply_mem _)) ?_
  intro w hw
  have hc : J (-J w) = w := by rw [map_neg,hJ,neg_neg]
  rw [← map_sub, ← hc,J.inner_map_map]
  exact W.starProjection_inner_eq_zero u _ (W.neg_mem (h _ hw))

theorem TorusSample.mean_complex (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    (u : E) : M.mean (J u) = J (M.mean u) := by
  let L : E →L[ℝ] E := J.toContinuousLinearEquiv.toContinuousLinearMap
  change (∫ x, M.tangentProjection (J u) x ∂M.ρ) = L (∫ x, M.tangentProjection u x ∂M.ρ)
  rw [← L.integral_comp_comm (M.proj_integrable u)]
  apply integral_congr_ae
  filter_upwards [h,M.ortho] with x hx ho
  change M.tangentProjection _ _ = J (M.tangentProjection _ _)
  rw [← M.projection_on_plane ho,← M.projection_on_plane ho,projection_complex J _ hJ hx]

theorem TorusSample.mean_pow_complex (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    (n : ℕ) (u : E) : (M.mean ^ n) (J u) = J ((M.mean ^ n) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,M.mean_complex J hJ h]


theorem TorusSample.proj_correlation_integrable (u v : E) :
    Integrable (fun x => ∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫) M.ρ := by
  have h := (M.proj_integrable v).const_inner (𝕜 := ℝ) u
  simp only [tangentProjection,inner_sum,real_inner_smul_right] at h
  simpa only [mul_comm (inner ℝ v _) (inner ℝ u _)] using h

theorem TorusSample.mean_J_inner (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    (u v : E) : ⟪J u,M.mean (J v)⟫ = ⟪u,M.mean v⟫ := by
  rw [M.mean_complex J hJ h,J.inner_map_map]

end
end Bogomolov
