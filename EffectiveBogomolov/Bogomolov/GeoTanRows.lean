import Bogomolov.GeoTanStandardPair

/-! Constant covector rows and their oriented determinants. The
target is standard complex Euclidean space, regarded as a real vector
space with its paired orthonormal basis. -/
namespace Bogomolov
open Set Module Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ} {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev GeoRows (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ι → E →L[ℝ] ℝ

def geoRowMatrix (L : GeoRows ι E) (T : ι → E) := Matrix.of fun i j => L i (T j)

def geoRowsMap (L : GeoRows (GeoPair d) E) : E →L[ℝ] GeoParam d :=
  ∑ i, (L i).smulRight (geoParamBasis d i)

theorem geoRowsMap_apply (L : GeoRows (GeoPair d) E) (v : E) :
    geoRowsMap L v = ∑ i, L i v • geoParamBasis d i :=
  map_sum (ContinuousLinearMap.apply ℝ (GeoParam d) v)
    (fun i => (L i).smulRight (geoParamBasis d i)) _

theorem geoRowsMap_entry (L : GeoRows (GeoPair d) E) (v : E) (i : GeoPair d) :
    ⟪geoParamBasis d i,geoRowsMap L v⟫ = L i v := by
  rw [geoRowsMap_apply,inner_sum]
  simp [real_inner_smul_right,orthonormal_iff_ite.mp (geoParamBasis d).orthonormal,
    -Fintype.sum_sum_type]

theorem geoRowsMap_matrix (L : GeoRows (GeoPair d) E) (F : GeoParam d →ₗ[ℝ] E) :
    LinearMap.toMatrix (geoParamBasis d).toBasis (geoParamBasis d).toBasis
      ((geoRowsMap L).toLinearMap.comp F) = geoRowMatrix L (F ∘ geoParamBasis d) := by
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    geoRowsMap_entry]
  rfl

theorem geoRowsMap_det (L : GeoRows (GeoPair d) E) (F : GeoParam d →ₗ[ℝ] E) :
    LinearMap.det ((geoRowsMap L).toLinearMap.comp F) =
      (geoRowMatrix L (F ∘ geoParamBasis d)).det := by
  rw [← LinearMap.det_toMatrix (geoParamBasis d).toBasis,geoRowsMap_matrix]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem geoRowMatrix_update (L : GeoRows ι E) (T : ι → E) (i : ι) (a : E →L[ℝ] ℝ) :
    geoRowMatrix (Function.update L i a) T = (geoRowMatrix L T).updateRow i (a ∘ T) := by
  ext k j
  by_cases h : k = i
  · subst k
    simp [geoRowMatrix]
  · simp [geoRowMatrix,Function.update_of_ne h,Matrix.updateRow_ne h]

def geoRowTest (L : GeoRows ι E) (T : ι → E) (i : ι) : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun a := (geoRowMatrix (Function.update L i a) T).det
  map_add' a b := by
    simp only [geoRowMatrix_update]
    exact Matrix.det_updateRow_add _ _ (a ∘ T) (b ∘ T)
  map_smul' c a := by
    simp only [geoRowMatrix_update,RingHom.id_apply]
    exact Matrix.det_updateRow_smul _ _ _ _

theorem geoRowTest_chain (L : GeoRows (GeoPair d) E) (T : GeoPair d → E)
    (i : GeoPair d) (a : GeoParam d →L[ℝ] ℝ) :
    geoRowTest L T i (a.comp (geoRowsMap L)) =
      a (geoParamBasis d i) * (geoRowMatrix L T).det := by
  let M := geoRowMatrix L T
  let c := fun j => a (geoParamBasis d j)
  have he : (a.comp (geoRowsMap L)) ∘ T = ∑ j, c j • M j := by
    funext k
    rw [Function.comp_apply,ContinuousLinearMap.comp_apply,geoRowsMap_apply,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
  change (geoRowMatrix _ T).det = _
  rw [geoRowMatrix_update,he]
  exact Matrix.det_updateRow_sum M i c

end
end Bogomolov