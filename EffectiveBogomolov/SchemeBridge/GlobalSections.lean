import SchemeBridge.PointFrame

/-! Global sections as a vector space over the ground field.
The definition agrees with the degree-zero cohomology convention. -/
open CategoryTheory AlgebraicGeometry Faltings TopologicalSpace
open Stacks.ProjectiveFromSections (resT resO resM_smul eq_of_smul_eq_smul)
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))

def globalModule (M : Y.Modules) : ModuleCat.{u} K :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
    ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).obj M)

variable {M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y M]

theorem PointFrame.value_add {t : Spec (.of K) ⟶ Y} (E : PointFrame M t)
    (s r : Γ(M,⊤)) : E.value (s+r) = E.value s + E.value r := by
  unfold PointFrame.value
  rw [← map_add]
  apply congrArg
  apply eq_of_smul_eq_smul E.basis E.trivializes
  rw [← E.eq_smul,add_smul,← E.eq_smul,← E.eq_smul]
  exact map_add _ _ _

theorem PointFrame.value_smul (t : RationalPoint f) (E : PointFrame M t.val)
    (a : K) (s : globalModule f M) : E.value (a • s : globalModule f M) = a * E.value s := by
  let r : Γ(M,⊤) := s
  let v : Γ(Spec (.of K),⊤) := (Scheme.ΓSpecIso (.of K)).inv a
  change E.value ((f.appLE ⊤ ⊤ (le_refl _)) v • r) = _
  let c := resO (le_top : E.U ≤ ⊤) (f.appTop v)
  have he : pointEval t.val E.U E.mem c = a := pointEval_top t.property E.mem a
  have ha : f.appLE ⊤ ⊤ (le_refl _) = f.appTop := f.appLE_eq_app
  rw [ha]
  conv_rhs => rw [← he]
  change E.value (f.appTop v • r) = pointEval t.val E.U E.mem c *
    pointEval t.val E.U E.mem (E.coeff r)
  rw [← map_mul]
  apply E.value_of_smul
  rw [resT,resM_smul,mul_smul]
  exact congrArg (c • ·) (E.eq_smul s)

def PointFrame.evalLinear (t : RationalPoint f) (E : PointFrame M t.val) :
    globalModule f M →ₗ[K] K where
  toFun s := E.value s
  map_add' s r := E.value_add s r
  map_smul' a s := PointFrame.value_smul f t E a s

end SchemeBridge
end

