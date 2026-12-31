import SchemeBridge.DiagonalMap

/-! The Hilbert function in all sufficiently large even degrees. -/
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

open Filter Bogomolov
variable [IsAlgClosed K] {Y : Scheme.{u}} (i : Y ⟶ A.left) [IsClosedImmersion i] [IsIntegral Y]

theorem diagonal_hilbert_rank (hs : (pointsOfImmersion i).Nonempty) :
    ∀ᶠ d : ℕ in atTop, hilbert (locusIdeal (coord A φ) (pointsOfImmersion i)) (2*d) =
      (Module.finrank K (globalModule (i ≫ A.hom) (pairBundle (diagonalMap φ i) d d)) : ℤ) := by
  let _ := diagonalMap_closed φ i
  obtain ⟨d₀,hd⟩ := eventually_biSection_surjective (diagonalMap φ i)
  rw [← toAmbient_range i] at hs ⊢
  let e := Equiv.ofInjective (toAmbient i) (toAmbient_injective i)
  have he (x : Set.range (toAmbient i)) :
      (e.symm x).val ≫ i = (asSection A x.val).val := by
    rw [← section_toAmbient]
    exact congrArg (fun y => (asSection A y).val) (congrArg Subtype.val (e.apply_symm_apply x))
  have hx (x : Set.range (toAmbient i)) :
      represents ((e.symm x).val ≫ i ≫ φ.hom) (coord A φ x.val) := by
    rw [← Category.assoc,he]
    exact coord_represents φ x.val
  refine eventually_atTop.mpr ⟨d₀,fun d h => ?_⟩
  rw [two_mul]
  exact diagonal_biSection_dimension (i ≫ A.hom) (coord A φ) _ hs e.symm e.symm.surjective
    (diagonalMap φ i) (fun x => by rw [diagonalMap_fst]; exact hx x)
    (fun x => by rw [diagonalMap_snd]; exact hx x) d d (hd d d h h)

omit [IsAlgClosed K] [IsIntegral Y] in
theorem globalModule_finrank_congr {f : Y ⟶ Spec (.of K)}
    {M N : Y.Modules} (e : M ≅ N) :
    Module.finrank K (globalModule f M) = Module.finrank K (globalModule f N) := by
  let J := SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))
  let R := ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  exact (R.mapIso (J.mapIso e)).toLinearEquiv.finrank_eq

end SchemeBridge
end

