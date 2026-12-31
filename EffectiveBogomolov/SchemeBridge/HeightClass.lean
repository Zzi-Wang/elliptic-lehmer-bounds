import SchemeBridge.PolarizedEmbedding
import Mordell.Height.Class.Basic
import Bogomolov.CanonicalApprox

/-! The Tate limit for projective coordinates is a Weil height for the
original rational class, in the sense of the Mordell height machine. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Picard
open scoped MonoidalCategory MonObj
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

open Bogomolov TensorProduct

theorem rational_multiple {M : Type*} [AddCommGroup M] (p : M) (k : ℕ)
    {m : ℕ} (hm : 0 < m) :
    (k • p) ⊗ₜ[ℤ] (1 : ℚ) =
      (k*m) • TensorProduct.comm ℤ ℚ M (((m:ℚ)⁻¹) ⊗ₜ[ℤ] p) := by
  rw [TensorProduct.comm_tmul,mul_smul,← TensorProduct.tmul_smul m,nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity : (m:ℚ) ≠ 0),TensorProduct.smul_tmul']

variable (L : Polarization A) [Smooth A.hom] {k : ℕ}

omit [IsAbelianVariety K A] in
theorem embeddingClass_normalized (hφ : mapPic φ.hom = k • L.pic) :
    Faltings.embeddingClass A.hom (.of ⟨n,φ⟩) ⊗ₜ[ℤ] (1 : ℚ) =
      (k*L.denominator) • TensorProduct.comm ℤ ℚ _ L.rational := by
  rw [embeddingClass_pic,hφ]
  exact rational_multiple L.pic k L.positive

variable [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

def sectionCanonical (m : ℕ) := canonical (coord A φ) m ∘ (asSection A).symm

omit [Smooth A.hom] in
theorem sectionCanonical_asSection (m : ℕ) (x : Points A) :
    sectionCanonical φ m (asSection A x) = canonical (coord A φ) m x := by
  rw [sectionCanonical, Function.comp_apply, Equiv.symm_apply_apply]

theorem sectionCanonical_height (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic) :
    Faltings.IsHeightOfClass A.hom (TensorProduct.comm ℤ ℚ _ L.rational)
      (sectionCanonical φ (k*L.denominator)) := by
  obtain ⟨d,hd⟩ := exists_polarized_veronese φ L hφ
  obtain ⟨hd',⟨H⟩⟩ := hd d le_rfl
  obtain ⟨C,hC⟩ := canonical_veronese_error hd' (coord_nonzero A φ)
    H.toKummerPresentation (k*L.denominator)
  refine ⟨k*L.denominator,.of ⟨n,φ⟩,mul_pos hk L.positive,embeddingClass_normalized φ L hφ,
    C,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (asSection A).surjective x
  simp only [Faltings.EmbeddingGroup.height,FreeAddCommGroup.lift_apply_of,
    sectionCanonical_asSection,coord_height]
  exact hC y

end SchemeBridge
end

