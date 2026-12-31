import SchemeBridge.Cube
import SchemeBridge.BiPicard
import SchemeBridge.BiValues
import SchemeBridge.CoordHeight

/-! The two pairs of morphisms in the theorem of the square. -/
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

variable {B : Over (Spec (.of K))}

abbrev pairMap (a b : B ⟶ A) : B.left ⟶ projPair K n :=
  pullback.lift (a.left ≫ φ.hom) (b.left ≫ φ.hom)
    (by simp only [projMap,Category.assoc,φ.hom_over,Over.w])

omit [GrpObj A] [IsAbelianVariety K A] in
theorem pairMap_fst (a b : B ⟶ A) : pairFst (pairMap φ a b) = a.left ≫ φ.hom :=
  pullback.lift_fst _ _ _

omit [GrpObj A] [IsAbelianVariety K A] in
theorem pairMap_snd (a b : B ⟶ A) : pairSnd (pairMap φ a b) = b.left ≫ φ.hom :=
  pullback.lift_snd _ _ _

abbrev inputPair := pairMap φ (fst A A) (snd A A)
abbrev outputPair := pairMap φ (fst A A * snd A A) (fst A A / snd A A)

omit [GrpObj A] [IsAbelianVariety K A] in
theorem inputPair_closed : IsClosedImmersion (inputPair φ) := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    (f' := projMap K n) (g' := projMap K n)
    φ.isClosedImmersion φ.isClosedImmersion φ.hom_over.symm φ.hom_over.symm

variable [IsAlgClosed K]

theorem coord_represents (x : Points A) :
    represents ((asSection A x).val ≫ φ.hom) (coord A φ x) :=
  ⟨by rw [Category.assoc,projMap,φ.hom_over,(asSection A x).property],
    coord_nonzero A φ x,coord_point A φ x⟩

theorem pairMap_represents (x y : Points A) (a b : B ⟶ A) (t : Over.mk (𝟙 (Spec (.of K))) ⟶ B)
    (hx : t ≫ a = x.toMul) (hy : t ≫ b = y.toMul) :
    represents (t.left ≫ pairFst (pairMap φ a b)) (coord A φ x) ∧
    represents (t.left ≫ pairSnd (pairMap φ a b)) (coord A φ y) := by
  rw [pairMap_fst,pairMap_snd,← Category.assoc,← Category.assoc,← Over.comp_left,
    ← Over.comp_left,hx,hy]
  exact ⟨coord_represents φ x,coord_represents φ y⟩

theorem inputPair_represents (x y : Points A) :
    let t := (lift x.toMul y.toMul).left
    represents (t ≫ pairFst (inputPair φ)) (coord A φ x) ∧
      represents (t ≫ pairSnd (inputPair φ)) (coord A φ y) :=
  pairMap_represents φ x y _ _ _ (lift_fst _ _) (lift_snd _ _)

theorem outputPair_represents (x y : Points A) :
    let t := (lift x.toMul y.toMul).left
    represents (t ≫ pairFst (outputPair φ)) (coord A φ (x+y)) ∧
      represents (t ≫ pairSnd (outputPair φ)) (coord A φ (x-y)) :=
  pairMap_represents φ (x+y) (x-y) _ _ _
    (by rw [MonObj.comp_mul,lift_fst,lift_snd]; rfl)
    (by rw [GrpObj.comp_div,lift_fst,lift_snd]; rfl)

end SchemeBridge
end

