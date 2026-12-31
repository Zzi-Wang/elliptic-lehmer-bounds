import Bogomolov.GeoTanPairedFrame
import Bogomolov.GeoTanComplexVolume

/-! The positively paired real orthonormal basis of standard complex
Euclidean space, and the linear maps determined by paired frames. -/
namespace Bogomolov
open Set Module
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}

def geoParamJ (d : ℕ) : GeoParam d ≃ₗᵢ[ℝ] GeoParam d where
  toFun x := Complex.I • x
  invFun x := -(Complex.I • x)
  map_add' _ _ := smul_add _ _ _
  map_smul' t x := smul_comm _ _ _
  left_inv x := by simp only [smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  right_inv x := by simp only [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  norm_map' x := by change ‖Complex.I • x‖ = ‖x‖; rw [norm_smul,Complex.norm_I,one_mul]

theorem geoParamJ_square (x : GeoParam d) : geoParamJ d (geoParamJ d x) = -x := by
  change Complex.I • Complex.I • x = _
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem geoParam_real_inner (x y : GeoParam d) :
    ⟪x,y⟫ = (inner ℂ x y).re := by
  have h := real_inner_eq_re_inner ℂ x y
  exact (congrArg (fun k : InnerProductSpace ℝ (GeoParam d) =>
    @inner ℝ _ k.toInner x y) (geoParam_inner d)).symm.trans h

theorem geoParam_orthonormal (d : ℕ) :
    Orthonormal ℝ (geoPairFrame (geoParamJ d) (EuclideanSpace.basisFun (Fin d) ℂ)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  apply (geoPairFrame_iff _).mpr
  constructor
  · apply orthonormal_iff_ite.mpr
    intro i j
    rw [geoParam_real_inner,orthonormal_iff_ite.mp b.orthonormal]
    split <;> rfl
  · intro i j
    change ⟪b i,Complex.I • b j⟫ = _
    rw [geoParam_real_inner,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    split <;> simp

def geoParamBasis (d : ℕ) : OrthonormalBasis (GeoPair d) ℝ (GeoParam d) :=
  OrthonormalBasis.mk (geoParam_orthonormal d) (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card (geoParam_orthonormal d).linearIndependent,
      Fintype.card_sum,Fintype.card_fin,geoParam_rank,two_mul])).ge

theorem geoParamBasis_apply (i : GeoPair d) :
    geoParamBasis d i = geoPairFrame (geoParamJ d) (EuclideanSpace.basisFun (Fin d) ℂ) i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

theorem geoParamBasis_pair (i : Fin d) :
    geoParamJ d (geoParamBasis d (.inl i)) = geoParamBasis d (.inr i) := by
  rw [geoParamBasis_apply,geoParamBasis_apply]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E ≃ₗᵢ[ℝ] E) (T : Fin d → E)

def geoPairMap : GeoParam d →ₗ[ℝ] E :=
  (geoParamBasis d).toBasis.constr ℝ (geoPairFrame J T)

theorem geoPairMap_apply (i : GeoPair d) :
    geoPairMap J T (geoParamBasis d i) = geoPairFrame J T i :=
  Basis.constr_basis _ _ _ _

theorem geoPairMap_range :
    LinearMap.range (geoPairMap J T) = Submodule.span ℝ (range (geoPairFrame J T)) := by
  have h : Submodule.span ℝ (range (geoParamBasis d)) = ⊤ := (geoParamBasis d).toBasis.span_eq
  rw [LinearMap.range_eq_map,← h,Submodule.map_span,← range_comp,
    show geoPairMap J T ∘ geoParamBasis d = geoPairFrame J T from funext (geoPairMap_apply J T)]

theorem geoPairMap_complex (hJ : ∀ x, J (J x) = -x) (z : GeoParam d) :
    geoPairMap J T (Complex.I • z) = J (geoPairMap J T z) := by
  let U := geoPairMap J T
  have h : U.comp (geoParamJ d).toLinearEquiv.toLinearMap = J.toLinearEquiv.toLinearMap.comp U := by
    apply (geoParamBasis d).toBasis.ext
    rintro (i|i)
    · change geoPairMap J T (geoParamJ d (geoParamBasis d (.inl i))) =
        J (geoPairMap J T (geoParamBasis d (.inl i)))
      rw [geoParamBasis_pair,geoPairMap_apply,geoPairMap_apply]
      rfl
    · change geoPairMap J T (geoParamJ d (geoParamBasis d (.inr i))) =
        J (geoPairMap J T (geoParamBasis d (.inr i)))
      rw [← geoParamBasis_pair,geoParamJ_square,map_neg,geoPairMap_apply,geoParamBasis_pair,
        geoPairMap_apply]
      exact (hJ _).symm
  exact LinearMap.congr_fun h z

def geoPairIsometry (h : Orthonormal ℝ (geoPairFrame J T)) : GeoParam d →ₗᵢ[ℝ] E :=
  (geoPairMap J T).isometryOfOrthonormal
    (v := (geoParamBasis d).toBasis) (geoParamBasis d).orthonormal
    (by rw [OrthonormalBasis.coe_toBasis,show geoPairMap J T ∘ geoParamBasis d =
      geoPairFrame J T from funext (geoPairMap_apply J T)]; exact h)

end
end Bogomolov