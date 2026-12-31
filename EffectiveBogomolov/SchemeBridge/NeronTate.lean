import SchemeBridge.HeightPolar
import Mordell.NeronTate.Basic

/-! The canonical height on actual abelian-variety points.
The theorem combines projectivity, the high Veronese addition formulas,
the limit construction and the identification with the height machine. -/
open CategoryTheory AlgebraicGeometry Faltings Bogomolov
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

theorem abelian_projective : IsProjectiveVariety K A.hom :=
  ⟨isProjectiveMorphism_of_isProjective_of_isAffine (f := A.hom)
    (isProjective_of_isAbelianVariety K A)⟩

variable {A} [IsAlgClosed K] (L : Polarization A)

theorem Polarization.model :
    let _ := abelian_projective A
    ∃ (k n : ℕ) (φ : Faltings.ProjectiveEmbedding A.hom n) (d : ℕ),
      0 < k ∧ mapPic φ.hom = k • L.pic ∧ 0 < d ∧
      Nonempty (PolarizedModel (veronese d ∘ coord A φ)) := by
  let _ := abelian_projective A
  exact L.exists_model

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem sectionCanonical_neronTate [IsProjectiveVariety K A.hom]
    {n k : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)
    (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic) :
    IsNeronTateHeight A L.rational (sectionCanonical φ (k*L.denominator)) := by
  let _ := smooth_of_isAbelianVariety K A
  obtain ⟨b,hs,hb⟩ := sectionCanonical_quadratic φ L hφ (k*L.denominator)
  refine ⟨⟨_,sectionCanonical_height φ L hk hφ,0,fun x => by simp⟩,b,hs,0,fun p => ?_⟩
  rw [AddMonoidHom.zero_apply,add_zero]
  exact hb ((asSection A).symm p)

theorem Polarization.exists_neronTate :
    ∃ h, IsNeronTateHeight A L.rational h := by
  let _ := abelian_projective A
  obtain ⟨k,n,φ,hk,hφ⟩ := L.exists_embedding
  exact ⟨_,sectionCanonical_neronTate L φ hk hφ⟩

def Polarization.height (p : Points A) : ℝ :=
  L.exists_neronTate.choose (asSection A p)

theorem Polarization.height_spec :
    IsNeronTateHeight A L.rational (L.height ∘ (asSection A).symm) := by
  have he : L.height ∘ (asSection A).symm = L.exists_neronTate.choose := by
    funext p
    simp only [Function.comp_apply,Polarization.height,Equiv.apply_symm_apply]
  rw [he]
  exact L.exists_neronTate.choose_spec

end SchemeBridge
end

