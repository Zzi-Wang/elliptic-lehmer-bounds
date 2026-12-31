import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic
import SchemeBridge.BiFiber
import Mordell.AlgebraicGeometry.PicardPullback
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow

/-! Integral Picard classes of bidegree sheaves on a product of projective spaces. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Faltings
open scoped MonoidalCategory LinearAlgebra.Projectivization
open Stacks.Picard Stacks.AlgebraicGeometry.ProjTwistTensorPow
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafInternalHom.schemeMonoidalCategory
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse
variable {K : Type u} [Field K] {n : ℕ} {Y : Scheme.{u}}

attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

def bundlePic (M : Y.Modules) [h : Stacks.Ample.IsInvertibleModule Y M] :
    Stacks.Picard.ofScheme Y :=
  Y.picardClass M (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry Y.presheaf _ M h)

theorem bundlePic_iso {M N : Y.Modules}
    [Stacks.Ample.IsInvertibleModule Y M] [Stacks.Ample.IsInvertibleModule Y N] :
    bundlePic M = bundlePic N ↔ Nonempty (M ≅ N) :=
  Y.picardClass_eq_iff _ _ _ _

theorem bundlePic_tensor (M N : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] [Stacks.Ample.IsInvertibleModule Y N] :
    bundlePic (M ⊗ N) = bundlePic M + bundlePic N :=
  by
    let hM := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry Y.presheaf _ M inferInstance
    let hN := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry Y.presheaf _ N inferInstance
    have hT := @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ Y.presheaf
      Y.ringCatIsSheaf _ _ _ _ hM hN
    exact ((Y.picardClass_eq_iff _ _ _ hT).mpr
      ⟨Stacks.TensorSheafSpellingIso.monoidalTensorIso Y M N⟩).trans
      (Y.picardClass_tensorSheaf M N hM hN hT).symm

theorem bundlePic_pull {Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z M] :
    bundlePic ((Scheme.Modules.pullback f).obj M) = schemePullbackClassHom f (bundlePic M) :=
  (Faltings.schemePullbackClassHom_picardClass f M _).symm

def hyperPic (K : Type u) [Field K] (n : ℕ) : ofScheme (projectiveSpaceOver n (Spec (.of K))) :=
  bundlePic (projTwisting K n 1)

def mapPic (f : Y ⟶ projectiveSpaceOver n (Spec (.of K))) :=
  schemePullbackClassHom f (hyperPic K n)

theorem twistPic_add (K : Type u) [Field K] (n : ℕ) (d e : ℤ) :
    bundlePic (projTwisting K n (d+e)) =
    bundlePic (projTwisting K n d) + bundlePic (projTwisting K n e) := by
  rw [← bundlePic_tensor]
  exact bundlePic_iso.mpr ⟨(twistOverMulIso n (Spec (.of K)) d e).symm ≪≫
    (Stacks.TensorSheafSpellingIso.monoidalTensorIso _ _ _).symm⟩

private theorem pic_nat_aux {P : Type*} [AddCommGroup P] (f : ℤ → P)
    (h : ∀ d e, f (d+e) = f d + f e) (d : ℕ) : f d = d • f 1 := by
  induction d with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    have hz := h 0 0
    rw [add_zero] at hz
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  | succ d ih => rw [Nat.cast_succ,h,ih,succ_nsmul]

theorem twistPic_nat (K : Type u) [Field K] (n d : ℕ) :
    bundlePic (projTwisting K n d) = d • hyperPic K n :=
  pic_nat_aux (fun a => bundlePic (projTwisting K n a)) (twistPic_add K n) d

theorem pullPic_comp {Z W : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ W) (M : ofScheme W) :
    schemePullbackClassHom f (schemePullbackClassHom g M) = schemePullbackClassHom (f ≫ g) M :=
  schemePullbackClass_comp f g M

theorem pairBundle_pic (ψ : Y ⟶ projPair K n) (d e : ℕ) :
    bundlePic (pairBundle ψ d e) = d • mapPic (pairFst ψ) + e • mapPic (pairSnd ψ) := by
  unfold pairBundle
  rw [bundlePic_pull,bundlePic_tensor,bundlePic_pull (pullback.fst (projMap K n) (projMap K n)),
    bundlePic_pull (pullback.snd (projMap K n) (projMap K n)),
    twistPic_nat,twistPic_nat,
    map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,pullPic_comp,pullPic_comp]
  rfl

end SchemeBridge
end

