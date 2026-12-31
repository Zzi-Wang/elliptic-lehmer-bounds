import Bogomolov.GeoTanAlternating
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The determinant of a rank-one shear and the transformation law
for the alternating symplectic product in tangent coordinates. -/
namespace Bogomolov
open Set Module Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def geoShear (a : E →ₗ[ℝ] ℝ) (v : E) : E →ₗ[ℝ] E :=
  LinearMap.id + a.smulRight v

theorem geoShear_apply (a : E →ₗ[ℝ] ℝ) (v x : E) : geoShear a v x = x + a x • v := rfl

variable [Fintype ι]

theorem geoShear_det (b : Basis ι ℝ E) (a : E →ₗ[ℝ] ℝ) (v : E) :
    LinearMap.det (geoShear a v) = 1 + a v := by
  classical
  let u := fun i => b.repr v i
  let w := fun i => a (b i)
  have he : LinearMap.toMatrix b b (a.smulRight v) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit w := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,u,w,mul_comm]
  have hh : w ⬝ᵥ u = a v := by
    conv_rhs => rw [← b.sum_repr v,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [geoShear,← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,hh]

variable [FiniteDimensional ℝ E] {d : ℕ} (J : E ≃ₗᵢ[ℝ] E)

theorem geoAlternating_change (F : GeoParam d →ₗ[ℝ] E) (A : GeoParam d →ₗ[ℝ] GeoParam d) :
    geoAlternating J ((F.comp A) ∘ geoParamBasis d) =
      LinearMap.det A * geoAlternating J (F ∘ geoParamBasis d) := by
  let b := finBasis ℝ E
  rw [geoAlternating_expansion J b,geoAlternating_expansion J b,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← geoRowsMap_det,← LinearMap.comp_assoc,LinearMap.det_comp,geoRowsMap_det]
  ring

omit [FiniteDimensional ℝ E] in
theorem geoShear_pair (hJ : ∀ x, J (J x) = -x) (a : E →ₗ[ℝ] ℝ) (v x y : E) :
    ⟪J (geoShear a v x),geoShear a v y⟫ =
      ⟪J x,y⟫ + a x * ⟪J v,y⟫ + a y * ⟪J x,v⟫ := by
  have hz : ⟪J v,v⟫ = 0 := by linarith [geoJ_skew J hJ v v,real_inner_comm v (J v)]
  rw [geoShear_apply,geoShear_apply,map_add,map_smul,inner_add_right,inner_add_left,
    inner_smul_right,inner_add_left,real_inner_smul_left,real_inner_smul_left,hz]
  ring

theorem geoShear_frame (hJ : ∀ x, J (J x) = -x) {T : Fin d → E}
    (ho : Orthonormal ℝ (geoPairFrame J T)) {U : Submodule ℝ E}
    (hs : Submodule.span ℝ (range (geoPairFrame J T)) = U) (a : E →ₗ[ℝ] ℝ) (v : E) :
    geoAlternating J (geoShear a v ∘ geoPairFrame J T) =
      (1 + a (U.starProjection v)) * geoOrientationFactor d := by
  let R := geoPairFrame J T
  let F := geoPairMap J T
  let w := U.starProjection v
  have hr : LinearMap.range F = U := (geoPairMap_range J T).trans hs
  obtain ⟨z,hz⟩ := (show w ∈ LinearMap.range F by rw [hr]; exact U.starProjection_apply_mem _)
  let A := geoShear (a.comp F) z
  have hT : F ∘ geoParamBasis d = R := funext (geoPairMap_apply J T)
  have hF : (F.comp A) ∘ geoParamBasis d = geoShear a w ∘ R := by
    funext i
    have h : F (geoParamBasis d i) = R i := congrFun hT i
    simp only [Function.comp_apply,LinearMap.comp_apply,A,geoShear_apply,map_add,map_smul,hz,h]
  have hM (i) : J (R i) ∈ U := by
    obtain ⟨j,c,he⟩ := geoPairFrame_rotate J hJ T i
    rw [show J (R i) = _ from he]
    exact U.smul_mem _ (hs ▸ Submodule.subset_span (mem_range_self j))
  have he (i) : ⟪J (R i),w⟫ = ⟪J (R i),v⟫ := by
    rw [show w = U.starProjection v from rfl,← U.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.mpr (hM i)]
  have hv (i) : ⟪J w,R i⟫ = ⟪J v,R i⟫ := by
    rw [geoJ_skew J hJ,geoJ_skew J hJ,real_inner_comm _ w,real_inner_comm _ v,he]
  have heq : geoAlternating J (geoShear a v ∘ R) = geoAlternating J (geoShear a w ∘ R) := by
    simp only [geoAlternating,Function.comp_apply,geoShear_pair J hJ,he,hv]
  rw [show geoAlternating J (geoShear a v ∘ geoPairFrame J T) = _ from heq,← hF,
    geoAlternating_change,hT,show geoAlternating J R = _ from geoAlternating_frame J hJ ho,
    show LinearMap.det A = _ from geoShear_det (geoParamBasis d).toBasis (a.comp F) z,
    LinearMap.comp_apply,hz]

end
end Bogomolov