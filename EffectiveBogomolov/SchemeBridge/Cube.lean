import SchemeBridge.Polarization
import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube

/-! The power law and theorem of the square for an arbitrary symmetric
polarization, using the theorem of the cube over the given field. -/
open CategoryTheory AlgebraicGeometry Stacks.Groupoids Stacks.Picard
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] (L : Polarization A)

theorem Polarization.pullback_multiple (n : ℤ) :
    schemePullbackClassHom ((𝟙 A : A ⟶ A) ^ n).left L.pic = (n^2) • L.pic :=
  L.squared (hasTheoremOfTheCube K A) n

theorem Polarization.pullback_multiple_iso (n : ℤ) :
    Nonempty (pullbackOver ((𝟙 A : A ⟶ A) ^ n) L.bundle ≅
      Stacks.SheafOfModules.schemeTensorPower A.left L.bundle L.invertible (n^2)) :=
  L.squared_iso (hasTheoremOfTheCube K A) n

variable {B : Over (Spec (.of K))}

omit [IsAbelianVariety K A] in
theorem Polarization.pullback_unit :
    schemePullbackClassHom (1 : B ⟶ A).left L.pic = 0 :=
  (L.pullback_pic _).trans (pullbackPicardClass_one _ _)

omit [IsAbelianVariety K A] in
theorem Polarization.pullback_negative (b : B ⟶ A) :
    schemePullbackClassHom (b⁻¹).left L.pic = schemePullbackClassHom b.left L.pic := by
  have hinv : schemePullbackClassHom (GrpObj.inv (X := A)).left L.pic = L.pic :=
    (L.pullback_pic _).trans L.symmetric
  rw [Hom.inv_def,Over.comp_left]
  exact (schemePullbackClass_comp b.left (GrpObj.inv (X := A)).left L.pic).symm.trans
    (congrArg (schemePullbackClassHom b.left) hinv)

theorem Polarization.square (a b : B ⟶ A) :
    schemePullbackClassHom (a*b).left L.pic + schemePullbackClassHom (a/b).left L.pic =
      2 • (schemePullbackClassHom a.left L.pic + schemePullbackClassHom b.left L.pic) := by
  have h (c : B ⟶ A) :
      schemePullbackClassHom (a*b*c).left L.pic + schemePullbackClassHom a.left L.pic +
        schemePullbackClassHom b.left L.pic + schemePullbackClassHom c.left L.pic =
      schemePullbackClassHom (a*b).left L.pic + schemePullbackClassHom (a*c).left L.pic +
        schemePullbackClassHom (b*c).left L.pic := by
    simp only [L.pullback_pic]
    exact pullbackPicardClass_cubeRelation A (hasTheoremOfTheCube K A) L.bundle L.invertible a b c
  have ht := h b⁻¹
  rw [mul_inv_cancel_right,mul_inv_cancel,L.pullback_unit,add_zero,L.pullback_negative] at ht
  rw [div_eq_mul_inv,← ht,two_nsmul]
  abel

end SchemeBridge
end
