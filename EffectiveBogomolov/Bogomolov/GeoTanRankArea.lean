import Bogomolov.GeoTanRankMap
import Bogomolov.ComplexPlanes

/-! Exact area ratio for a metric change in a single complex
direction. The Jacobian is affine in the change of squared length. -/
namespace Bogomolov
open Set Module InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {u : E} {t : ℝ} {J : E ≃ₗᵢ[ℝ] E}
    (W : Submodule ℝ E)

theorem geoRankUpdate_subspace (u v : E) (t : ℝ) (x y : W) :
    ⟪x,geoRankUpdate (W.orthogonalProjectionOnto u) (W.orthogonalProjectionOnto v) t y⟫ =
      ⟪(x:E),geoRankUpdate u v t y⟫ := by
  simp only [geoRankUpdate_apply,geoPairRank_apply,inner_add_right,real_inner_smul_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

theorem geoRankChange_area (hJ : ∀ x, J (J x) = -x) (hW : ∀ x ∈ W, J x ∈ W)
    (ht : 0 < 1+t*‖u‖^2) :
    metricAreaScale (geoRankChange hJ u t ht) W =
      1 + geoRankCoefficient u t * ‖W.starProjection u‖^2 := by
  let R := geoRankChange hJ u t ht
  let f := R.toContinuousLinearMap.comp W.subtypeL
  let p := W.orthogonalProjectionOnto
  let a := geoRankCoefficient u t
  have ho : ⟪p u,p (J u)⟫ = 0 := by
    change ⟪W.starProjection u,W.starProjection (J u)⟫ = 0
    rw [projection_complex J W hJ hW]
    exact geoRank_orthogonal_imag hJ _
  have hn : ‖p (J u)‖ = ‖p u‖ := by
    change ‖W.starProjection (J u)‖ = ‖W.starProjection u‖
    rw [projection_complex J W hJ hW,J.norm_map]
  have h (x y : W) : ⟪x,geoRankUpdate (p u) (p (J u)) a y⟫ = ⟪f x,f y⟫ :=
    (geoRankUpdate_subspace W _ _ _ _ _).trans (geoRankChange_gram hJ ht _ _).symm
  have h₁ := geo_gram_operator_det f.toLinearMap _ h (stdOrthonormalBasis ℝ W)
  rw [geoRankUpdate_det a ho hn] at h₁
  change Real.sqrt (Matrix.gram ℝ (fun i => f.toLinearMap (stdOrthonormalBasis ℝ W i))).det = _
  rw [h₁,Real.sqrt_sq (geoRankCoefficient_pos ht (norm_nonneg _)
    (W.norm_orthogonalProjectionOnto_apply_le u)).le]
  rfl

end
end Bogomolov