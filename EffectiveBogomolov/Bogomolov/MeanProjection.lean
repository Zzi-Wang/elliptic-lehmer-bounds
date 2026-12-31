import Bogomolov.TorusSample
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The mean tangent operator is constructed by integration. It is
self-adjoint; a vector is in its kernel precisely if it is orthogonal
to the tangent directions almost everywhere. -/
namespace Bogomolov
open MeasureTheory Module
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ)

def TorusSample.tangentProjection (u : E) (x : X) :=
  ∑ k, ⟪u,M.T x k⟫ • M.T x k

theorem TorusSample.proj_integrable (u : E) : Integrable (M.tangentProjection u) M.ρ := by
  unfold TorusSample.tangentProjection
  apply integrable_finsetSum
  intro k _
  have hm : Measurable (fun x => ⟪u,M.T x k⟫ • M.T x k) :=
    ((innerSL ℝ u).continuous.measurable.comp (M.hT k)).smul (M.hT k)
  apply Integrable.of_bound hm.aestronglyMeasurable ‖u‖
  filter_upwards [M.ortho] with x hx
  rw [norm_smul,Real.norm_eq_abs,hx.norm_eq_one,mul_one]
  simpa only [hx.norm_eq_one,mul_one] using abs_real_inner_le_norm u (M.T x k)

def TorusSample.mean : E →ₗ[ℝ] E where
  toFun u := ∫ x, M.tangentProjection u x ∂M.ρ
  map_add' u v := by
    rw [← integral_add (M.proj_integrable u) (M.proj_integrable v)]
    simp only [TorusSample.tangentProjection,inner_add_left,add_smul,Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [RingHom.id_apply,← integral_smul,TorusSample.tangentProjection,
      real_inner_smul_left,mul_smul,Finset.smul_sum]

theorem TorusSample.mean_inner (u v : E) :
    ⟪u,M.mean v⟫ = ∫ x, ∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫ ∂M.ρ := by
  change ⟪u,∫ x, M.tangentProjection v x ∂M.ρ⟫ = _
  rw [← integral_inner (M.proj_integrable v)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [TorusSample.tangentProjection,inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right,mul_comm]

theorem TorusSample.mean_symmetric : M.mean.IsSymmetric := by
  intro u v
  rw [real_inner_comm,M.mean_inner,M.mean_inner]
  simp only [mul_comm (inner ℝ v _) (inner ℝ u _)]

theorem TorusSample.mean_quadratic (u : E) :
    ⟪u,M.mean u⟫ = ∫ x, ∑ k, ⟪u,M.T x k⟫^2 ∂M.ρ := by
  simp only [M.mean_inner,sq]

theorem TorusSample.square_integrable (u : E) :
    Integrable (fun x => ∑ k, ⟪u,M.T x k⟫^2) M.ρ := by
  have h := (M.proj_integrable u).const_inner (𝕜 := ℝ) u
  simpa only [TorusSample.tangentProjection,inner_sum,real_inner_smul_right,sq] using h

theorem TorusSample.mean_range (u : E) :
    0 ≤ ⟪u,M.mean u⟫ ∧ ⟪u,M.mean u⟫ ≤ ‖u‖^2 := by
  rw [M.mean_quadratic]
  refine ⟨integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),?_⟩
  apply (integral_mono_ae (M.square_integrable u) (integrable_const (‖u‖^2)) ?_).trans
  · simp
  · filter_upwards [M.ortho] with x hx
    simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm _ u] using
      hx.sum_inner_products_le (s := Finset.univ) u

theorem TorusSample.mean_zero_iff (u : E) :
    ⟪u,M.mean u⟫ = 0 ↔ ∀ᵐ x ∂M.ρ, ∀ k, ⟪u,M.T x k⟫ = 0 := by
  rw [M.mean_quadratic,integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (M.square_integrable u)]
  constructor
  · intro he
    filter_upwards [he] with x hx
    intro k
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg ⟪u,M.T x j⟫)).mp hx k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp h
  · intro he
    filter_upwards [he] with x hx
    simp [hx]

theorem TorusSample.mean_kernel (u : E) :
    M.mean u = 0 ↔ ∀ᵐ x ∂M.ρ, ∀ k, ⟪u,M.T x k⟫ = 0 := by
  constructor
  · intro h
    exact (M.mean_zero_iff u).mp (by rw [h,inner_zero_right])
  · intro he
    change (∫ x, M.tangentProjection u x ∂M.ρ) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    simp [TorusSample.tangentProjection,hx]

theorem TorusSample.mean_trace (b : OrthonormalBasis ι ℝ E) :
    ∑ i, ⟪b i,M.mean (b i)⟫ = (Fintype.card κ : ℝ) := by
  simp_rw [M.mean_quadratic]
  rw [← integral_finsetSum _ (fun i _ => M.square_integrable (b i))]
  have he : (fun x => ∑ i, ∑ k, ⟪b i,M.T x k⟫ ^ 2) =ᵐ[M.ρ]
      fun _ => (Fintype.card κ : ℝ) := by
    filter_upwards [M.ortho] with x hx
    rw [Finset.sum_comm]
    simp [b.sum_sq_inner_right,hx.norm_eq_one]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

end
end Bogomolov
