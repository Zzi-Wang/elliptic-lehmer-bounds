import Bogomolov.GeoTanRankArea

/-! The compressed inverse Gram operator. After multiplication by
the area ratio its contribution to a mixed trace is affine. -/
namespace Bogomolov
open Set Module InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {u v : E} {t : ℝ} {J : E ≃ₗᵢ[ℝ] E}
    (W : Submodule ℝ E)

theorem geoPairRank_project (u v x : E) :
    geoPairRank (W.starProjection u) (W.starProjection v) x =
      W.starProjection (geoPairRank u v (W.starProjection x)) := by
  rw [geoPairRank_apply,geoPairRank_apply,map_add,map_smul,map_smul,
    W.inner_starProjection_left_eq_right,W.inner_starProjection_left_eq_right]

omit [FiniteDimensional ℝ E] in
theorem geoPairRank_solve {w z : E} (a : ℝ) (ho : ⟪u,v⟫ = 0) (hn : ‖v‖ = ‖u‖)
    (h : w + a • geoPairRank u v w = z) :
    (1+a*‖u‖^2) • w = (1+a*‖u‖^2) • z - a • geoPairRank u v z := by
  rw [← h,map_add,map_smul,geoPairRank_square ho hn]
  module

def geoPulledProjection (R : E ≃L[ℝ] E) : Module.End ℝ E :=
  R.symm.toLinearEquiv.toLinearMap *
    (W.map R.toLinearEquiv.toLinearMap).starProjection.toLinearMap *
    LinearMap.adjoint R.symm.toLinearEquiv.toLinearMap

theorem geoPulledProjection_eq (R : E ≃L[ℝ] E) (G : Module.End ℝ E)
    (hg : ∀ x y, ⟪R x,R y⟫ = ⟪x,G y⟫) (x : E) :
    let y := geoPulledProjection W R x
    y ∈ W ∧ W.starProjection (G y) = W.starProjection x := by
  intro y
  let W' := W.map R.toLinearEquiv.toLinearMap
  let z := LinearMap.adjoint R.symm.toLinearEquiv.toLinearMap x
  have he : R y = W'.starProjection z := R.apply_symm_apply _
  have hy : y ∈ W := by
    obtain ⟨w,hw,h⟩ := W'.starProjection_apply_mem z
    exact (R.injective (show R w = R y from h.trans he.symm)) ▸ hw
  refine ⟨hy,?_⟩
  have huh (w : E) (hw : w ∈ W) : ⟪G y - x,w⟫ = 0 := by
    have h := W'.starProjection_inner_eq_zero z (R w) ⟨w,hw,rfl⟩
    have hz : ⟪z,R w⟫ = ⟪x,w⟫ := by
      rw [show z = LinearMap.adjoint R.symm.toLinearEquiv.toLinearMap x from rfl,
        LinearMap.adjoint_inner_left]
      exact congrArg (fun a => ⟪x,a⟫) (R.symm_apply_apply _)
    rw [inner_sub_left,hz,← he,real_inner_comm (R w),hg,real_inner_comm (G y)] at h
    rw [inner_sub_left]
    linarith
  have hz : W.starProjection (G y - x) = 0 := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W.zero_mem) _
    intro w hw
    rw [sub_zero,huh _ hw]
  rwa [map_sub,sub_eq_zero] at hz

theorem geoRankChange_projection (hJ : ∀ x, J (J x) = -x) (hW : ∀ x ∈ W, J x ∈ W)
    (ht : 0 < 1+t*‖u‖^2) :
    let a := geoRankCoefficient u t
    let p := W.starProjection u
    (1+a*‖p‖^2) • geoPulledProjection W (geoRankChange hJ u t ht) =
      (1+a*‖p‖^2) • W.starProjection.toLinearMap - a • geoPairRank p (J p) := by
  intro a p
  apply LinearMap.ext
  intro x
  let R := geoRankChange hJ u t ht
  let y := geoPulledProjection W R x
  obtain ⟨hy,he⟩ := geoPulledProjection_eq W R _ (geoRankChange_gram hJ ht) x
  have hp : W.starProjection y = y := W.starProjection_eq_self_iff.mpr hy
  have h : y + a • geoPairRank p (J p) y = W.starProjection x := by
    unfold p
    rw [← projection_complex J W hJ hW,geoPairRank_project,hp]
    rw [geoRankUpdate_apply,map_add,map_smul,hp] at he
    exact he
  have he' := geoPairRank_solve a (geoRank_orthogonal_imag hJ p) (J.norm_map _) h
  have hz : geoPairRank p (J p) (W.starProjection x) = geoPairRank p (J p) x := by
    unfold p
    rw [← projection_complex J W hJ hW,geoPairRank_project,geoPairRank_project,
      W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)]
  rw [hz] at he'
  exact he'

end
end Bogomolov