import SchemeBridge.DiagonalHilbert
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

/-! Line-bundle comparison for the Hilbert function in even degrees. -/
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

open Bogomolov Filter

theorem bundlePic_power_iso {Y : Scheme.{u}} (M N : Y.Modules)
    [hM : Stacks.Ample.IsInvertibleModule Y M] [Stacks.Ample.IsInvertibleModule Y N]
    (b : ℕ) (hh : bundlePic N = b • bundlePic M) :
    Nonempty (N ≅ Scheme.Modules.tensorPowerModules M (b : ℤ)) := by
  let h := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry Y.presheaf _ M hM
  have he : bundlePic N = Y.picardClass _ (Stacks.SheafOfModules.isInvertible_schemeTensorPower
      Y M h (b : ℤ)) := by
    refine hh.trans (Eq.trans ?_
      (Stacks.SheafOfModules.picardClass_schemeTensorPower Y M h (b : ℤ)).symm)
    rw [natCast_zsmul]
    rfl
  obtain ⟨e⟩ := (Y.picardClass_eq_iff _ _ _ _).mp he
  exact ⟨e ≪≫ Stacks.PowerFamilyBridge.tensorPowerModuleIso Y M b ≪≫
    (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso Y M b).symm⟩

variable [IsAlgClosed K] {Y : Scheme.{u}} (i : Y ⟶ A.left) [IsClosedImmersion i] [IsIntegral Y]
    (L : Polarization A) {k : ℕ}

theorem diagonal_hilbert_power (hφ : mapPic φ.hom = k • L.pic)
    (hs : (pointsOfImmersion i).Nonempty) :
    let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
    ∀ᶠ d : ℕ in atTop, hilbert (locusIdeal (coord A φ) (pointsOfImmersion i)) (2*d) =
      (Module.finrank K (globalModule (i ≫ A.hom)
        (Scheme.Modules.tensorPowerModules ((Scheme.Modules.pullback i).obj L.bundle)
          (↑(k*(2*d)) : ℤ))) : ℤ) := by
  let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  filter_upwards [diagonal_hilbert_rank φ i hs] with d hd
  have hp : bundlePic (pairBundle (diagonalMap φ i) d d) =
      (k*(2*d)) • bundlePic ((Scheme.Modules.pullback i).obj L.bundle) := by
    rw [diagonalMap_pic φ i L hφ,bundlePic_pull]
    rfl
  obtain ⟨e⟩ := bundlePic_power_iso _ _ _ hp
  exact hd.trans (congrArg Nat.cast (globalModule_finrank_congr (f := i ≫ A.hom) e))

end SchemeBridge
end

