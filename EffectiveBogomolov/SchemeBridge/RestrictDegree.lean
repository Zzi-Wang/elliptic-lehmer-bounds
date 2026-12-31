import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DegreeExpansion
import StacksFrontier.AlgebraicGeometry.AmplePullbackCovering.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

/-! Relative degree agrees with the absolute degree on the closed subscheme. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PaperVExpansion
open Stacks.SheafOfModules.Invertible (tensorPower)
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsProper f]
    (i : Y ⟶ X) [IsClosedImmersion i] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M]

theorem restrict_ample (hM : Scheme.Modules.IsAmple X M) :
    Scheme.Modules.IsAmple Y ((Scheme.Modules.pullback i).obj M) :=
  Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
    (Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding i M
      (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X M hM)
      (Or.inl ⟨inferInstance,inferInstance⟩))

theorem degree_restrict (hM : Scheme.Modules.IsAmple X M)
    (r : ℕ) (hr : topologicalKrullDim Y = r) :
    degreeWithRespectTo K f i r hr M hM =
      degreeWithRespectTo K (i ≫ f) (𝟙 Y) r hr ((Scheme.Modules.pullback i).obj M)
        (restrict_ample i M hM) := by
  let N := (Scheme.Modules.pullback i).obj M
  let P := (Scheme.Modules.pullback (𝟙 Y)).obj N
  have e := (Scheme.Modules.pullbackId Y).app N
  have : ∀ _ : Fin r, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M :=
    fun _ => inferInstance
  have : ∀ _ : Fin r, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property N :=
    fun _ => inferInstance
  have : ∀ _ : Fin r, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property P :=
    fun _ => inferInstance
  rw [degreeWithRespectTo_eq_selfIntersectionNumber,degreeWithRespectTo_eq_selfIntersectionNumber,
    selfIntersectionNumber_eq_intersectionNumber,selfIntersectionNumber_eq_intersectionNumber,
    intersectionNumber_eq_sum_eulerCharacteristic,intersectionNumber_eq_sum_eulerCharacteristic]
  refine Finset.sum_congr rfl fun T _ => congrArg (_ * ·) ?_
  let v : Fin r → ℤ := fun j => if j ∈ T then 1 else 0
  obtain ⟨a⟩ := exists_twistedSheafUnitIsoTensorPower (fun _ : Fin r => N) N (fun _ => Iso.refl _) v
  obtain ⟨b⟩ := exists_twistedSheafUnitIsoTensorPower (fun _ : Fin r => P) N (fun _ => e) v
  simp only [Category.id_comp]
  exact @eulerCharacteristic_eq_of_iso K _ Y (i ≫ f) _ _ _
    (isCoherent_twistedSheafUnitPullback K f i (fun _ : Fin r => M) v)
    (isCoherent_twistedSheafUnitPullback K (i ≫ f) (𝟙 Y) (fun _ : Fin r => N) v)
    (a ≪≫ b.symm)

end SchemeBridge
end

