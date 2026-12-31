import Bogomolov.GeoTanPolarChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Rank-one and paired Hermitian determinant updates.
The formulas apply also when the projected direction vanishes. -/
namespace Bogomolov
open Set Module InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def geoRank (u : E) : Module.End ℝ E := (rankOne ℝ u u).toLinearMap

def geoPairRank (u v : E) : Module.End ℝ E := geoRank u + geoRank v

def geoRankUpdate (u v : E) (t : ℝ) : Module.End ℝ E := 1 + t • geoPairRank u v

theorem geoRank_apply (u x : E) : geoRank u x = ⟪u,x⟫ • u := rfl

theorem geoPairRank_apply (u v x : E) :
    geoPairRank u v x = ⟪u,x⟫ • u + ⟪v,x⟫ • v := rfl

theorem geoRankUpdate_apply (u v : E) (t : ℝ) (x : E) :
    geoRankUpdate u v t x = x + t • geoPairRank u v x := rfl

theorem geoRank_orthogonal {u v : E} (h : ⟪u,v⟫ = 0) :
    geoRank u * geoRank v = 0 := by
  ext x
  rw [mul_apply_eq_comp,geoRank_apply,geoRank_apply,real_inner_smul_right,h,mul_zero,zero_smul]
  rfl

variable [FiniteDimensional ℝ E]

theorem geoRank_trace (u : E) (L : Module.End ℝ E) :
    LinearMap.trace ℝ E (geoRank u * L) = ⟪u,L u⟫ :=
  LinearMap.trace_smulRight ((innerSL ℝ u).toLinearMap.comp L) u

theorem geoRank_det (u : E) (t : ℝ) :
    LinearMap.det (1 + t • geoRank u) = 1 + t * ‖u‖^2 := by
  let a := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (t • u)
  let b := (innerSL ℝ u).toLinearMap
  have ha : t • geoRank u = a.comp b := by
    ext x
    change t • ⟪u,x⟫ • u = ⟪u,x⟫ • t • u
    exact smul_comm _ _ _
  have hb : 1 + b.comp a = (1 + t*‖u‖^2) • (1 : Module.End ℝ ℝ) := by
    apply LinearMap.ext
    intro x
    change x + ⟪u,x • t • u⟫ = (1+t*‖u‖^2)*x
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  let c := (stdOrthonormalBasis ℝ E).toBasis
  let e := Basis.singleton Unit ℝ
  rw [ha,← LinearMap.det_toMatrix c,map_add,LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp c e c,Matrix.det_one_add_mul_comm,← LinearMap.toMatrix_comp e c e,
    ← LinearMap.toMatrix_one e,← map_add,LinearMap.det_toMatrix,hb,LinearMap.det_smul]
  simp

theorem geoRankUpdate_det {u v : E} (t : ℝ) (ho : ⟪u,v⟫ = 0) (hn : ‖v‖ = ‖u‖) :
    LinearMap.det (geoRankUpdate u v t) = (1+t*‖u‖^2)^2 := by
  have h : geoRankUpdate u v t = (1+t • geoRank u)*(1+t • geoRank v) := by
    rw [geoRankUpdate,geoPairRank,smul_add,add_mul,one_mul,mul_add,mul_one,
      smul_mul_assoc,mul_smul_comm,geoRank_orthogonal ho,smul_zero,smul_zero,add_zero]
    abel
  rw [h,map_mul,geoRank_det,geoRank_det,hn,← sq]

end
end Bogomolov