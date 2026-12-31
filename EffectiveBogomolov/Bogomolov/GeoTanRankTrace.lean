import Bogomolov.GeoTanRankInverse

/-! Trace of the mixed area coefficient in one real direction.
Complex invariance pairs the direction with its imaginary mate. -/
namespace Bogomolov
open Set Module InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open LinearMap
variable [FiniteDimensional ℝ E] {u : E} {t : ℝ} {J : E ≃ₗᵢ[ℝ] E}
    (W : Submodule ℝ E) {L : Module.End ℝ E}

theorem geoRank_project_norm (u : E) : ⟪u,W.starProjection u⟫ = ‖W.starProjection u‖^2 := by
  have h := Submodule.starProjection_inner_eq_zero u _ (W.starProjection_apply_mem u)
  rwa [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at h

theorem geoCutWeight_rank (u : E) :
    geoCutWeight W.starProjection (rankOne ℝ u u) = ‖W.starProjection u‖^2 := by
  change trace ℝ E (W.starProjection.toLinearMap * geoRank u) = _
  rw [LinearMap.trace_mul_comm,geoRank_trace]
  exact geoRank_project_norm W u

theorem geoMixedWeight_rank (u : E) (L : Module.End ℝ E) :
    geoMixedWeight L W.starProjection (rankOne ℝ u u) =
      trace ℝ E (W.starProjection.toLinearMap * L)/2 * ‖W.starProjection u‖^2 -
        ⟪W.starProjection u,L (W.starProjection u)⟫ := by
  have he (M : Module.End ℝ E) : trace ℝ E (M * (rankOne ℝ u u).toLinearMap) = ⟪u,M u⟫ :=
    (LinearMap.trace_mul_comm _ _ _).trans (geoRank_trace u M)
  rw [geoMixedWeight,he,he,W.inner_starProjection_left_eq_right,
    ← geoRank_project_norm W u]
  rfl

theorem geoPulledProjection_trace (R : E ≃L[ℝ] E) (L : Module.End ℝ E) :
    trace ℝ E ((W.map R.toLinearEquiv.toLinearMap).starProjection.toLinearMap * geoLeviChange R L) =
      trace ℝ E (geoPulledProjection W R * L) := by
  rw [geoLeviChange,← mul_assoc,← mul_assoc,LinearMap.trace_mul_cycle,geoPulledProjection]
  simp only [mul_assoc]

theorem geoRankChange_trace (hJ : ∀ x, J (J x) = -x) (hW : ∀ x ∈ W, J x ∈ W)
    (ht : 0 < 1+t*‖u‖^2) (hL : ∀ x, ⟪J x,L (J x)⟫ = ⟪x,L x⟫) :
    let R := geoRankChange hJ u t ht
    metricAreaScale R W *
      (trace ℝ E ((W.map R.toLinearEquiv.toLinearMap).starProjection.toLinearMap *
        geoLeviChange R L) / 2) =
      trace ℝ E (W.starProjection.toLinearMap * L)/2 +
        geoRankCoefficient u t * geoMixedWeight L W.starProjection (rankOne ℝ u u) := by
  intro R
  let a := geoRankCoefficient u t
  let p := W.starProjection u
  have hp : (1+a*‖p‖^2) • geoPulledProjection W R =
      (1+a*‖p‖^2) • W.starProjection.toLinearMap - a • geoPairRank p (J p) :=
    geoRankChange_projection W hJ hW ht
  have he := congrArg (fun M => trace ℝ E (M * L)) hp
  rw [smul_mul_assoc,sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,map_smul,
    geoPairRank,add_mul,map_add,geoRank_trace,geoRank_trace,hL] at he
  simp only [smul_eq_mul] at he
  rw [geoPulledProjection_trace,geoMixedWeight_rank]
  have hR : metricAreaScale R W = 1+a*‖p‖^2 := geoRankChange_area W hJ hW ht
  rw [hR]
  unfold a p at he ⊢
  linarith only [he]

end
end Bogomolov