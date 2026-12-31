import Bogomolov.Primitive
import Mathlib.LinearAlgebra.BilinearMap

/-! The self-product calculation after fixing the common 2r−2 factors.
The index property is isolated and is not declared as a global fact. -/
namespace Bogomolov
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

structure TripleForm (M : Type*) [AddCommGroup M] [Module ℝ M] where
  ar : M →ₗ[ℝ] M →ₗ[ℝ] M →ₗ[ℝ] ℝ
  geo : M →ₗ[ℝ] M →ₗ[ℝ] ℝ
  sym : ∀ a b c, ar a b c = ar b a c
  swap : ∀ a b c, ar a b c = ar a c b
  nef : M → Prop
  positive : ∀ a b c, nef a → nef b → nef c → 0 ≤ ar a b c

def TripleForm.IndexAt (H : TripleForm M) (L : M) : Prop :=
  ∀ a, H.geo a L = 0 → H.ar a a L ≤ 0

variable (H : TripleForm M) (S Si Sj U V W : M) (β : ℝ)

def constantTerm := H.ar U U Sj + β^2 * H.ar S S Sj + 2*β * H.ar S U V

theorem primitive_signs (hSU : H.geo S V = 0) (hUS : H.geo U Sj = 0)
    (hβ : H.geo U V + β*H.geo S Sj = 0) :
    H.geo (U+β • S) (Sj+V) = 0 ∧ H.geo (-U+β • S) (Sj-V) = 0 := by
  simp only [map_add,map_neg,map_sub,map_smul,LinearMap.add_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,smul_eq_mul,hSU,hUS]
  constructor <;> linarith

theorem signed_square (B W L : M) (t : ℝ) :
    H.ar (B + t • W) (B + t • W) L =
      H.ar B B L + 2*t*H.ar W B L + t^2*H.ar W W L := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    H.sym B W L]
  ring

theorem constant_average :
    (H.ar (U+β • S) (U+β • S) (Sj+V) + H.ar (-U+β • S) (-U+β • S) (Sj-V))/2 =
      constantTerm H S Sj U V β := by
  rw [signed_square H U S, signed_square H (-U) S]
  simp only [map_add,map_sub,map_neg,LinearMap.neg_apply,constantTerm]
  ring

theorem vertical_average (hW : H.ar W S Sj = 0) (t : ℝ) :
    (H.ar (U+β • S+t • W) (U+β • S+t • W) (Sj+V) +
      H.ar (-U+β • S+t • W) (-U+β • S+t • W) (Sj-V))/2 =
      constantTerm H S Sj U V β + 2*t*H.ar W U V - t^2*(-H.ar W W Sj) := by
  rw [signed_square H (U+β • S) W, signed_square H (-U+β • S) W]
  have hc := constant_average H S Sj U V β
  have hl : H.ar W (U+β • S) (Sj+V) + H.ar W (-U+β • S) (Sj-V) = 2*H.ar W U V := by
    simp only [map_add,map_sub,map_neg,map_smul,LinearMap.add_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,smul_eq_mul,hW]
    ring
  have he : H.ar W W (Sj+V) + H.ar W W (Sj-V) = 2*H.ar W W Sj := by
    rw [map_add,map_sub]
    ring
  linear_combination hc + t*hl + (t^2/2)*he

theorem index_polynomial (hp : H.IndexAt (Sj+V)) (hn : H.IndexAt (Sj-V))
    (hSU : H.geo S V = 0) (hUS : H.geo U Sj = 0) (hβ : H.geo U V + β*H.geo S Sj = 0)
    (h0 : ∀ L, H.geo W L = 0) (hW : H.ar W S Sj = 0) :
    ∀ t : ℝ, constantTerm H S Sj U V β + 2*t*H.ar W U V - t^2*(-H.ar W W Sj) ≤ 0 := by
  intro t
  obtain ⟨h₁,h₂⟩ := primitive_signs H S Sj U V β hSU hUS hβ
  rw [← vertical_average H S Sj U V W β hW]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply add_nonpos
  · apply hp
    rw [map_add H.geo,LinearMap.add_apply,h₁,map_smul,LinearMap.smul_apply,h0,smul_zero,add_zero]
  · apply hn
    rw [map_add H.geo,LinearMap.add_apply,h₂,map_smul,LinearMap.smul_apply,h0,smul_zero,add_zero]

theorem constant_nef_bound (hS : H.nef S) (hj : H.nef Sj)
    (hi₁ : H.nef (Si+U)) (hi₂ : H.nef (Si-U))
    (hj₁ : H.nef (Sj+V)) (hj₂ : H.nef (Sj-V)) (hb : 0 ≤ β) :
    -constantTerm H S Sj U V β ≤ H.ar Si Si Sj + 2*β*H.ar S Si Sj := by
  have h₁ := H.positive _ _ _ hi₁ hi₁ hj
  have h₂ := H.positive _ _ _ hi₂ hi₂ hj
  have h₃ := H.positive _ _ _ hS hi₁ hj₁
  have h₄ := H.positive _ _ _ hS hi₂ hj₂
  have h₅ := H.positive _ _ _ hS hS hj
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h₁ h₂ h₃ h₄
  have ha : 0 ≤ H.ar Si Si Sj + H.ar U U Sj := by linarith
  have hc : 0 ≤ H.ar S Si Sj + H.ar S U V := by linarith
  unfold constantTerm
  linarith [mul_nonneg hb hc,mul_nonneg (sq_nonneg β) h₅]

theorem index_energy_nonneg (hp : H.IndexAt (Sj+V)) (hn : H.IndexAt (Sj-V))
    (h0 : ∀ L, H.geo W L = 0) : 0 ≤ -H.ar W W Sj := by
  have h₁ := hp W (h0 _)
  have h₂ := hn W (h0 _)
  rw [map_add] at h₁
  rw [map_sub] at h₂
  linarith

end
end Bogomolov
