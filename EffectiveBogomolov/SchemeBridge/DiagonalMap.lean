import SchemeBridge.DiagonalSeries
import SchemeBridge.BiKummer
import SchemeBridge.CoordinateDegree

/-! The diagonal of a projective embedding on an integral closed subscheme. -/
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

variable {Y : Scheme.{u}} (i : Y ⟶ A.left) [IsClosedImmersion i]

abbrev diagonalMap : Y ⟶ projPair K n :=
  pullback.lift (i ≫ φ.hom) (i ≫ φ.hom) rfl

omit [GrpObj A] [IsAbelianVariety K A] [IsClosedImmersion i] in
theorem diagonalMap_fst : pairFst (diagonalMap φ i) = i ≫ φ.hom := pullback.lift_fst _ _ _

omit [GrpObj A] [IsAbelianVariety K A] [IsClosedImmersion i] in
theorem diagonalMap_snd : pairSnd (diagonalMap φ i) = i ≫ φ.hom := pullback.lift_snd _ _ _

omit [GrpObj A] [IsAbelianVariety K A] in
theorem diagonalMap_closed : IsClosedImmersion (diagonalMap φ i) := by
  have : IsClosedImmersion (pairFst (diagonalMap φ i)) := by
    have := φ.isClosedImmersion
    rw [diagonalMap_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst (projMap K n) (projMap K n))

private theorem add_two_nsmul {M : Type*} [AddCommGroup M] (d k : ℕ) (x : M) :
    d • k • x + d • k • x = (k*(2*d)) • x := by
  rw [← add_smul,← mul_smul,mul_comm k,two_mul]

omit [IsAbelianVariety K A] [IsClosedImmersion i] in
theorem diagonalMap_pic (L : Polarization A) {k : ℕ} (hφ : mapPic φ.hom = k • L.pic) (d : ℕ) :
    bundlePic (pairBundle (diagonalMap φ i) d d) =
      (k*(2*d)) • schemePullbackClassHom i L.pic := by
  have hi : mapPic (i ≫ φ.hom) = k • schemePullbackClassHom i L.pic := by
    rw [← map_nsmul,← hφ]
    exact (pullPic_comp i φ.hom _).symm
  rw [pairBundle_pic,diagonalMap_fst,diagonalMap_snd,hi,add_two_nsmul]

variable [IsAlgClosed K]
omit [IsProjectiveVariety K A.hom]



def pointsOfImmersion : Set (Points A) :=
  atPoint A ⁻¹' (Set.range i)

def toAmbient (p : RationalPoint (i ≫ A.hom)) : Points A :=
  (asSection A).symm ⟨p.val ≫ i, by rw [Category.assoc,p.property]⟩

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] [IsClosedImmersion i] in
theorem section_toAmbient (p : RationalPoint (i ≫ A.hom)) :
    (asSection A (toAmbient i p)).val = p.val ≫ i := rfl

omit [IsClosedImmersion i] in
theorem point_toAmbient (p : RationalPoint (i ≫ A.hom)) :
    atPoint A (toAmbient i p) = i (p.val (IsLocalRing.closedPoint K)) := rfl

omit [GrpObj A] [IsAbelianVariety K A] [IsAlgClosed K] in
theorem toAmbient_injective : Function.Injective (toAmbient i) := by
  intro x y h
  have he := congrArg (fun z => (asSection A z).val) h
  exact Subtype.ext ((cancel_mono i).mp he)

theorem toAmbient_range : Set.range (toAmbient i) = pointsOfImmersion i := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(point_toAmbient i p).symm⟩
  · rintro ⟨y,hy⟩
    have hc : y ∈ closedPoints Y := by
      rw [← i.isClosedEmbedding.preimage_closedPoints]
      change i y ∈ closedPoints A.left
      rw [hy]
      exact (closedEquiv A x).property
    let t := pointOfClosedPoint (i ≫ A.hom) y hc
    refine ⟨⟨t,pointOfClosedPoint_comp _ _ _⟩,atPoint_injective A ?_⟩
    rw [point_toAmbient]
    exact (congrArg (fun z => i z) (pointOfClosedPoint_apply _ _ _ _)).trans hy

theorem pointsOfImmersion_ambient : pointsOfImmersion (A := A) (𝟙 A.left) = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨atPoint A x,rfl⟩

theorem pointsOfImmersion_subscheme (Z : Subvar A.left) :
    pointsOfImmersion (A := A) Z.val.subschemeι = pointsOn A Z := by
  unfold pointsOfImmersion pointsOn
  rw [Z.val.range_subschemeι]

end SchemeBridge
end

