import Bogomolov.GeoTanRankDet

/-! Linear deformations in a complex line and the corresponding
change of the real Hermitian form. -/
namespace Bogomolov
open Set Module InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u v : E} {t : ℝ} {J : E ≃ₗᵢ[ℝ] E}

theorem geoPairRank_symmetric (u v x y : E) :
    ⟪x,geoPairRank u v y⟫ = ⟪geoPairRank u v x,y⟫ := by
  simp only [geoPairRank_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x u,real_inner_comm x v]
  ring

theorem geoPairRank_square (ho : ⟪u,v⟫ = 0) (hn : ‖v‖ = ‖u‖) (x : E) :
    geoPairRank u v (geoPairRank u v x) = (‖u‖^2:ℝ) • geoPairRank u v x := by
  have h : ⟪v,u⟫ = 0 := (real_inner_comm u v).trans ho
  simp only [geoPairRank_apply,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,ho,h,mul_zero,add_zero,zero_add,smul_add,smul_smul]
  rw [mul_comm ⟪u,x⟫,mul_comm ⟪v,x⟫]

theorem geoRankUpdate_inner (ho : ⟪u,v⟫ = 0) (hn : ‖v‖ = ‖u‖)
    (t : ℝ) (x y : E) :
    ⟪geoRankUpdate u v t x,geoRankUpdate u v t y⟫ =
      ⟪x,geoRankUpdate u v (2*t+t^2*‖u‖^2) y⟫ := by
  have he : ⟪geoPairRank u v x,geoPairRank u v y⟫ = ‖u‖^2 * ⟪x,geoPairRank u v y⟫ := by
    rw [← geoPairRank_symmetric,geoPairRank_square ho hn,real_inner_smul_right]
  simp only [geoRankUpdate_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [he,geoPairRank_symmetric]
  ring

theorem geoRank_orthogonal_imag (hJ : ∀ x, J (J x) = -x) (u : E) :
    ⟪u,J u⟫ = 0 := by
  have h := J.inner_map_map u (J u)
  rw [hJ,inner_neg_right,real_inner_comm u (J u)] at h
  linarith

theorem geoRankUpdate_complex (hJ : ∀ x, J (J x) = -x)
    (u : E) (t : ℝ) (x : E) :
    geoRankUpdate u (J u) t (J x) = J (geoRankUpdate u (J u) t x) := by
  have he : ⟪u,J x⟫ = -⟪J u,x⟫ := by
    rw [← J.inner_map_map u (J x),hJ,inner_neg_right]
  simp only [geoRankUpdate_apply,geoPairRank_apply,map_add,map_smul,he,
    J.inner_map_map,hJ,neg_smul,smul_neg]
  rw [add_comm (-(⟪J u,x⟫ • u))]

def geoRankCoefficient (u : E) (t : ℝ) := 2*t+t^2*‖u‖^2

omit [InnerProductSpace ℝ E] in
theorem geoRankCoefficient_pos (ht : 0 < 1+t*‖u‖^2) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ ‖u‖) :
    0 < 1+geoRankCoefficient u t*r^2 := by
  by_cases h : 0 ≤ geoRankCoefficient u t
  · positivity
  have h₁ : 0 < 1+geoRankCoefficient u t*‖u‖^2 := by
    rw [show 1+geoRankCoefficient u t*‖u‖^2 = (1+t*‖u‖^2)^2 by
      unfold geoRankCoefficient; ring]
    positivity
  exact h₁.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr hu _) (le_of_not_ge h)))

variable [FiniteDimensional ℝ E]

def geoRankChange (hJ : ∀ x, J (J x) = -x) (u : E) (t : ℝ) (ht : 0 < 1+t*‖u‖^2) :
    E ≃L[ℝ] E := by
  let R := geoRankUpdate u (J u) t
  have h : LinearMap.det R ≠ 0 := by
    rw [geoRankUpdate_det t (geoRank_orthogonal_imag hJ u) (J.norm_map u)]
    positivity
  have hi : Function.Injective R :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr h)))
  exact (LinearEquiv.ofBijective R ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv

theorem geoRankChange_gram (hJ : ∀ x, J (J x) = -x) (ht : 0 < 1+t*‖u‖^2) (x y : E) :
    ⟪geoRankChange hJ u t ht x,geoRankChange hJ u t ht y⟫ =
      ⟪x,geoRankUpdate u (J u) (geoRankCoefficient u t) y⟫ :=
  geoRankUpdate_inner (geoRank_orthogonal_imag hJ _) (J.norm_map _) _ _ _

end
end Bogomolov