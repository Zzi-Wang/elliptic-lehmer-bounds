import SchemeBridge.BiEmbedding

/-! The theorem of the square identifies the two bundles for the addition laws. -/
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

private theorem pic_mul_add {M : Type*} [AddCommGroup M] (d k : ℕ) (x y : M) :
    d • k • x + d • k • y = d • k • (x+y) := by rw [smul_add,smul_add]

private theorem pic_two {M : Type*} [AddCommGroup M] (d k : ℕ) (x : M) :
    d • k • (2:ℕ) • x = (2*d) • k • x := by
  rw [mul_smul,smul_comm k (2:ℕ),smul_comm d (2:ℕ)]

variable (L : Polarization A) {k : ℕ}

omit [GrpObj A] [IsAbelianVariety K A] in
theorem embeddingClass_pic [Smooth A.hom] :
    Faltings.embeddingClass A.hom (.of ⟨n,φ⟩) = mapPic φ.hom := by
  rw [Faltings.embeddingClass_apply_of]
  exact (Stacks.Picard.pullbackClass_classOf _ _ _).symm

omit [IsAbelianVariety K A] in
theorem mapPic_multiple (hφ : mapPic φ.hom = k • L.pic)
    {B : Over (Spec (.of K))} (a : B ⟶ A) :
    mapPic (a.left ≫ φ.hom) = k • schemePullbackClassHom a.left L.pic := by
  rw [← map_nsmul,← hφ]
  exact (pullPic_comp a.left φ.hom _).symm

omit [IsAbelianVariety K A] in
theorem pairPic_multiple (hφ : mapPic φ.hom = k • L.pic)
    {B : Over (Spec (.of K))} (a b : B ⟶ A) (d : ℕ) :
    bundlePic (pairBundle (pairMap φ a b) d d) =
      d • k • (schemePullbackClassHom a.left L.pic + schemePullbackClassHom b.left L.pic) := by
  rw [pairBundle_pic,pairMap_fst,pairMap_snd,mapPic_multiple φ L hφ,
    mapPic_multiple φ L hφ]
  exact pic_mul_add d k _ _

theorem polarized_pair_iso (hφ : mapPic φ.hom = k • L.pic) (d : ℕ) :
    Nonempty (pairBundle (outputPair φ) d d ≅ pairBundle (inputPair φ) (2*d) (2*d)) := by
  apply bundlePic_iso.mp
  rw [outputPair,inputPair,pairPic_multiple φ L hφ,pairPic_multiple φ L hφ,L.square]
  exact pic_two d k _

end SchemeBridge
end

