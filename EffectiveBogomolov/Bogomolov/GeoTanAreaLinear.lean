import Bogomolov.GeoTanArea

/-! The Gram determinant is the metric area factor for a linear
injection into an arbitrary higher-dimensional Euclidean space. -/
namespace Bogomolov
open MeasureTheory Set Module Matrix
open scoped RealInnerProductSpace
noncomputable section

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]

def geoJacobian (L : W →L[ℝ] E) :=
  Real.sqrt (Matrix.gram ℝ (fun i => L (stdOrthonormalBasis ℝ W i))).det

theorem geoJacobian_continuous : Continuous (geoJacobian (W := W) (E := E)) := by
  unfold geoJacobian
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.gram_apply]
  fun_prop

theorem geoJacobian_nonneg (L : W →L[ℝ] E) : 0 ≤ geoJacobian L := Real.sqrt_nonneg _

theorem geoJacobian_comp_isometry (L : W →L[ℝ] W) (J : W →ₗᵢ[ℝ] E) :
    geoJacobian (J.toContinuousLinearMap.comp L) = |LinearMap.det L.toLinearMap| := by
  let b := stdOrthonormalBasis ℝ W
  have hg : gram ℝ (fun i => J (L (b i))) = gram ℝ (fun i => L (b i)) := by
    ext i j
    rw [gram_apply,gram_apply,J.inner_map_map]
  have hm : (Matrix.of fun i j => (b.repr (L (b j))) i) =
      LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap := by
    ext i j
    rw [Matrix.of_apply,LinearMap.toMatrix_apply]
    rfl
  change Real.sqrt (gram ℝ (fun i => J (L (b i)))).det = _
  rw [hg,Matrix.gram_eq_conjTranspose_mul b,hm,det_mul,det_conjTranspose,star_trivial,
    LinearMap.det_toMatrix,← sq,Real.sqrt_sq_eq_abs]

theorem geo_factor_linear {L : W →L[ℝ] E} (hL : Function.Injective L) :
    ∃ (J : W →ₗᵢ[ℝ] E) (T : W →L[ℝ] W),
      Function.Injective T ∧ L = J.toContinuousLinearMap.comp T := by
  let V := LinearMap.range L.toLinearMap
  have he : finrank ℝ V = finrank ℝ W := LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL
  let e := (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ V) (finCongr he.symm)
  let J := V.subtypeₗᵢ.comp e.toLinearIsometry
  let T := (e.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap.rangeRestrict).toContinuousLinearMap
  have h (x : W) : J (T x) = L x :=
    congrArg Subtype.val (e.apply_symm_apply (L.toLinearMap.rangeRestrict x))
  refine ⟨J,T,?_,ContinuousLinearMap.ext fun x => (h x).symm⟩
  intro a b hab
  exact hL ((h a).symm.trans ((congrArg J hab).trans (h b)))

theorem geoJacobian_pos {L : W →L[ℝ] E} (hL : Function.Injective L) : 0 < geoJacobian L := by
  obtain ⟨J,T,hi,rfl⟩ := geo_factor_linear hL
  rw [geoJacobian_comp_isometry]
  apply abs_pos.mpr
  exact (LinearMap.isUnit_det T.toLinearMap
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hi))).ne_zero

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]

theorem geoArea_linear {n : ℕ} (hn : finrank ℝ W = n) {L : W →L[ℝ] E}
    (hL : Function.Injective L) (s : Set W) :
    geoArea E n (L '' s) = ENNReal.ofReal (geoJacobian L) * volume s := by
  obtain ⟨J,T,_,rfl⟩ := geo_factor_linear hL
  rw [geoJacobian_comp_isometry]
  change geoArea E n ((J ∘ T) '' s) = _
  rw [Set.image_comp,geoArea_plane hn J.isometry]
  exact Measure.addHaar_image_linearMap volume T.toLinearMap s

end
end Bogomolov
