import SchemeBridge.BiKummer
import StacksFrontier.AlgebraicGeometry.AmpleRelativeFiniteType.Basic
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

/-! Passage from ampleness to homogeneous equations. The line bundle
and the two sets of coordinates are constructed, with no choice of
equations in the hypotheses. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Picard
open scoped MonoidalCategory MonObj
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]

variable (L : Polarization A)

theorem Polarization.exists_embedding :
    ∃ (k n : ℕ) (φ : Faltings.ProjectiveEmbedding A.hom n), 0 < k ∧
      mapPic φ.hom = k • L.pic := by
  let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  have ham := (Stacks.AmpleBridge.isAmple_iff_isAmple A.left L.bundle).mpr L.ample
  obtain ⟨k,hk,n,i,hi,he,⟨e⟩⟩ :=
    (Stacks.AmpleRelativeFiniteType.isAmple_iff_exists_hasImmersionTwistOver
      A.hom L.bundle).mp ham
  have hi' : i ≫ projMap K n = A.hom := he
  have hp : IsProper (i ≫ projMap K n) := by rw [hi']; infer_instance
  have : IsProper i := IsProper.of_comp _ (projMap K n)
  have hc := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  refine ⟨k,n,⟨i,hc,he⟩,hk,?_⟩
  have ht : A.left.picardClass (Stacks.Ample.tensorPowModule A.left L.bundle k) inferInstance =
      (k : ℤ) • L.pic :=
    ((A.left.picardClass_eq_iff _ _ _ _).mpr
      ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left L.bundle k).symm⟩).trans
      (Stacks.SheafOfModules.picardClass_schemeTensorPower A.left L.bundle L.invertible k)
  rw [natCast_zsmul] at ht
  change mapPic i = _
  unfold mapPic hyperPic
  rw [← bundlePic_pull]
  exact ((A.left.picardClass_eq_iff _ _ _ _).mpr ⟨e.symm⟩).trans ht

open Bogomolov

theorem Polarization.exists_model [IsAlgClosed K] :
    ∃ (k n : ℕ) (φ : Faltings.ProjectiveEmbedding A.hom n) (d : ℕ),
      0 < k ∧ mapPic φ.hom = k • L.pic ∧ 0 < d ∧
      Nonempty (PolarizedModel (veronese d ∘ coord A φ)) := by
  obtain ⟨k,n,φ,hk,hφ⟩ := L.exists_embedding
  obtain ⟨d,hd⟩ := exists_polarized_veronese φ L hφ
  exact ⟨k,n,φ,d,hk,hφ,hd d le_rfl⟩

end SchemeBridge
end

