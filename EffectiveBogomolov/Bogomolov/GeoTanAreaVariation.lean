import Bogomolov.GeoTanPseudo

/-! First variation of the Gram area factor. Only the component of
the variation in the image of the differential contributes to first
order. The normal component therefore drops out before taking traces. -/
namespace Bogomolov
open Set Module Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    {A : W →L[ℝ] E}

def geoGramMatrix (A : W →L[ℝ] E) :=
  Matrix.gram ℝ (fun i => A (stdOrthonormalBasis ℝ W i))

theorem geo_gram_det (A : W →L[ℝ] E) :
    (geoGramMatrix A).det = (geoJacobian A)^2 :=
  (Real.sq_sqrt (Matrix.posSemidef_gram ℝ _).det_nonneg).symm

theorem geoJacobian_smooth {n : ℕ∞ω} (ha : Function.Injective A) :
    ContDiffAt ℝ n geoJacobian A := by
  refine ContDiffAt.sqrt (f := fun B : W →L[ℝ] E => (geoGramMatrix B).det) ?_
    (Real.sqrt_pos.mp (geoJacobian_pos ha)).ne'
  apply geo_det_smooth (M := geoGramMatrix)
  intro i j
  simp only [geoGramMatrix,Matrix.gram_apply]
  exact (contDiffAt_id.clm_apply contDiffAt_const).inner ℝ
    (contDiffAt_id.clm_apply contDiffAt_const)

theorem geoJacobian_comp (ha : Function.Injective A) (B : W →L[ℝ] W) :
    geoJacobian (A.comp B) = geoJacobian A * |LinearMap.det B.toLinearMap| := by
  obtain ⟨J,T,_,rfl⟩ := geo_factor_linear ha
  rw [ContinuousLinearMap.comp_assoc,geoJacobian_comp_isometry,
    geoJacobian_comp_isometry,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,abs_mul]

theorem geo_gram_tangent_variation (ha : Function.Injective A) (B : W →L[ℝ] W) :
    HasDerivAt (fun t : ℝ => (geoGramMatrix
        (A.comp (ContinuousLinearMap.id ℝ W + t • B))).det)
      ((geoJacobian A)^2 * (2 * LinearMap.trace ℝ W B.toLinearMap)) 0 := by
  have hh := ((geo_det_direction B.toLinearMap).pow 2).const_mul ((geoJacobian A)^2)
  have hd : HasDerivAt (fun t : ℝ => geoJacobian A ^ 2 *
      LinearMap.det (LinearMap.id + t • B.toLinearMap) ^ 2)
      ((geoJacobian A)^2 * (2 * LinearMap.trace ℝ W B.toLinearMap)) 0 :=
    hh.congr_deriv (by simp)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [geo_gram_det,geoJacobian_comp ha,mul_pow,sq_abs,ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul]
  rfl

theorem geo_gram_jet {g : ℝ → W →L[ℝ] E} {B : W →L[ℝ] E}
    (hg : HasDerivAt g B 0) :
    HasDerivAt (fun t => (geoGramMatrix (g t)).det)
      (geoDetDelta (geoGramMatrix (g 0)) (fun i j =>
        ⟪g 0 (stdOrthonormalBasis ℝ W i),B (stdOrthonormalBasis ℝ W j)⟫ +
        ⟪B (stdOrthonormalBasis ℝ W i),g 0 (stdOrthonormalBasis ℝ W j)⟫)) 0 := by
  have h (v : W) : HasDerivAt (fun t => g t v) (B v) 0 := by
    simpa only [map_zero,add_zero] using hg.clm_apply (hasDerivAt_const 0 v)
  refine geo_det_curve (M := fun t => geoGramMatrix (g t)) (fun i j => ?_)
  simp only [geoGramMatrix,Matrix.gram_apply]
  exact (h _).inner ℝ (h _)

variable [FiniteDimensional ℝ E]

theorem geo_gram_variation {g : ℝ → W →L[ℝ] E} {B : W →L[ℝ] E}
    (hg : HasDerivAt g B 0) (ha : Function.Injective (g 0)) :
    HasDerivAt (fun t => (geoGramMatrix (g t)).det)
      ((geoJacobian (g 0))^2 * (2 * LinearMap.trace ℝ W
        ((geoPseudo (g 0)).comp B).toLinearMap)) 0 := by
  let L := (geoPseudo (g 0)).comp B
  let h := fun t : ℝ => (g 0).comp (ContinuousLinearMap.id ℝ W + t • L)
  have h0 : h 0 = g 0 := by simp [h]
  have hd : HasDerivAt h ((g 0).comp L) 0 := by
    have h' := (hasDerivAt_const (0:ℝ) (g 0)).clm_comp
      (((hasDerivAt_id' (0:ℝ)).smul_const L).const_add (ContinuousLinearMap.id ℝ W))
    exact h'.congr_deriv (by simp)
  have he (v w : W) : ⟪((g 0).comp L) v,g 0 w⟫ = ⟪B v,g 0 w⟫ := geoPseudo_inner ha _ _
  have he' (v w : W) : ⟪g 0 v,((g 0).comp L) w⟫ = ⟪g 0 v,B w⟫ := by
    rw [real_inner_comm,he,real_inner_comm]
  have ht := (geo_gram_jet hd).unique (geo_gram_tangent_variation ha L)
  simp only [h0,he,he'] at ht
  exact (geo_gram_jet hg).congr_deriv ht

theorem geo_jacobian_variation {g : ℝ → W →L[ℝ] E} {B : W →L[ℝ] E}
    (hg : HasDerivAt g B 0) (ha : Function.Injective (g 0)) :
    HasDerivAt (fun t => geoJacobian (g t))
      (geoJacobian (g 0) * LinearMap.trace ℝ W
        ((geoPseudo (g 0)).comp B).toLinearMap) 0 := by
  have hp := geoJacobian_pos ha
  have he : (geoGramMatrix (g 0)).det ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  refine ((geo_gram_variation hg ha).sqrt he).congr_deriv ?_
  change _ / (2 * geoJacobian (g 0)) = _
  field_simp

end
end Bogomolov