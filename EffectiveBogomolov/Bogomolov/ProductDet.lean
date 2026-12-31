import Bogomolov.GeoTanPaired
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! The area factor of a four-dimensional real Gram matrix
with two complex lines. -/
open Set Matrix
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

abbrev PlaneMatrix := Matrix (GeoPair 1) (GeoPair 1) ℝ

def planeEntry (c d : ℝ) : PlaneMatrix :=
  Matrix.of (Sum.elim (fun _ => Sum.elim (fun _ => c) (fun _ => d))
    (fun _ => Sum.elim (fun _ => -d) (fun _ => c)))

theorem planeEntry_norm (c d : ℝ) :
    (planeEntry c d)ᵀ * planeEntry c d = (c^2+d^2) • (1 : PlaneMatrix) := by
  ext i j
  rw [Matrix.mul_apply]
  cases i <;> cases j <;>
    simp [GeoPair,planeEntry,Fintype.sum_sum_type,Subsingleton.elim (_ : Fin 1) 0] <;> ring

def planeGram (a b c d : ℝ) :=
  fromBlocks (a • (1 : PlaneMatrix)) (planeEntry c d)
    (planeEntry c d)ᵀ (b • (1 : PlaneMatrix))

theorem planeGram_det {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    (planeGram a b c d).det = (a*b-(c^2+d^2))^2 := by
  let _ : Invertible (a • (1 : PlaneMatrix)) :=
    invertibleOfLeftInverse _ (a⁻¹ • (1 : PlaneMatrix))
      (by rw [smul_mul_assoc,mul_smul_comm,mul_one,inv_smul_smul₀ ha.ne'])
  have he : ⅟(a • (1 : PlaneMatrix)) = a⁻¹ • (1 : PlaneMatrix) := rfl
  rw [planeGram,det_fromBlocks₁₁,he,mul_smul_comm,mul_one,smul_mul_assoc,
    planeEntry_norm,smul_smul,← sub_smul,det_smul,det_smul,det_one]
  have hcard : Fintype.card (GeoPair 1) = 2 := by simp [GeoPair]
  rw [hcard,mul_one,mul_one,← mul_pow,mul_sub,mul_inv_cancel_left₀ ha.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem planeGram_nonneg (x u y : E) {a b c d : ℝ} (ha : 0 < a)
    (hx : ⟪x,x⟫ = a) (hu : ⟪u,u⟫ = a) (hy : ⟪y,y⟫ = b)
    (hxu : ⟪x,u⟫ = 0) (hxy : ⟪x,y⟫ = c) (huy : ⟪u,y⟫ = -d) :
    0 ≤ a*b-(c^2+d^2) := by
  have h : 0 ≤ ⟪a • y - c • x + d • u,a • y - c • x + d • u⟫ := real_inner_self_nonneg
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x y,
    real_inner_comm u y,real_inner_comm x u,hx,hu,hy,hxu,hxy,huy] at h
  apply nonneg_of_mul_nonneg_right _ ha
  linarith


theorem planeGram_sqrt {t : GeoPair 1 ⊕ GeoPair 1 → E} {a b c d : ℝ}
    (ht : gram ℝ t = planeGram a b c d) (hn : t (.inl (.inl 0)) ≠ 0) :
    Real.sqrt (gram ℝ t).det = a*b-(c^2+d^2) := by
  let i : GeoPair 1 ⊕ GeoPair 1 := .inl (.inl 0)
  let j : GeoPair 1 ⊕ GeoPair 1 := .inl (.inr 0)
  let k : GeoPair 1 ⊕ GeoPair 1 := .inr (.inl 0)
  have h (u v) : ⟪t u,t v⟫ = planeGram a b c d u v := congrArg (fun M => M u v) ht
  have hi : ⟪t i,t i⟫ = a := by rw [h]; simp [planeGram,i]
  have ha : 0 < a := hi ▸ real_inner_self_pos.mpr hn
  rw [ht,planeGram_det ha,Real.sqrt_sq]
  exact planeGram_nonneg (t i) (t j) (t k) ha hi
    (by rw [h]; simp [planeGram,j]) (by rw [h]; simp [planeGram,k])
    (by rw [h]; simp [planeGram,i,j]) (by rw [h]; simp [planeGram,i,k,planeEntry])
    (by rw [h]; simp [planeGram,j,k,planeEntry])

end
end Bogomolov
