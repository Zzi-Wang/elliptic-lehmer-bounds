import Bogomolov.GeoTanComplexVolume

/-! A change of Euclidean metric multiplies the area factor by
the Gram volume of the new metric on the original tangent plane. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem metric_span_basis {V : Submodule ℝ E} {T : κ → E}
    (ho : Orthonormal ℝ T) (hs : Submodule.span ℝ (range T) = V) :
    ∃ b : OrthonormalBasis κ ℝ V, ∀ i, (b i : E) = T i := by
  let u : κ → V := fun i => ⟨T i,hs ▸ Submodule.subset_span (mem_range_self i)⟩
  have hu : Orthonormal ℝ u := ⟨ho.1,fun _ _ h => ho.2 h⟩
  have h : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ (range u) := by
    apply (Submodule.map_le_map_iff_of_injective V.injective_subtype _ _).mp
    rw [Submodule.map_top,V.range_subtype,Submodule.map_span,← Set.range_comp]
    exact hs.ge
  exact ⟨OrthonormalBasis.mk hu h,fun i => by rw [OrthonormalBasis.coe_mk]⟩

def metricPlaneFactor (L : E →L[ℝ] F) (T : κ → E) :=
  Real.sqrt (gram ℝ (fun i => L (T i))).det

theorem metricPlaneFactor_continuous (L : E →L[ℝ] F) :
    Continuous (metricPlaneFactor (κ := κ) L) := by
  unfold metricPlaneFactor
  refine Continuous.sqrt (Continuous.matrix_det (continuous_matrix fun i j => ?_))
  simp only [gram_apply]
  fun_prop

theorem metricPlaneFactor_nonneg (L : E →L[ℝ] F) (T : κ → E) : 0 ≤ metricPlaneFactor L T :=
  Real.sqrt_nonneg _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]

theorem metricPlaneFactor_basis (L : W →L[ℝ] F) (b : OrthonormalBasis κ ℝ W) :
    geoJacobian L = metricPlaneFactor L b := by
  let M := (LinearMap.adjoint L.toLinearMap).comp L.toLinearMap
  have h (x y) : ⟪x,M y⟫ = ⟪L.toLinearMap x,L.toLinearMap y⟫ :=
    LinearMap.adjoint_inner_right L.toLinearMap x (L.toLinearMap y)
  have h₁ := geo_gram_operator_det L.toLinearMap M h (stdOrthonormalBasis ℝ W)
  have h₂ := geo_gram_operator_det L.toLinearMap M h b
  simp only [ContinuousLinearMap.coe_coe] at h₁ h₂
  rw [geoJacobian,metricPlaneFactor,h₁,h₂]

theorem metricPlaneFactor_span (L : E →L[ℝ] F) {V : Submodule ℝ E} {T : κ → E}
    (ho : Orthonormal ℝ T) (hs : Submodule.span ℝ (range T) = V) :
    metricPlaneFactor L T = geoJacobian (L.comp V.subtypeL) := by
  obtain ⟨b,hb⟩ := metric_span_basis ho hs
  rw [metricPlaneFactor_basis _ b]
  simp only [metricPlaneFactor,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,hb]

omit [DecidableEq κ] in
theorem metricJacobian_isometric_basis (L : E →L[ℝ] F)
    (V : Submodule ℝ E) (e : W ≃ₗᵢ[ℝ] V) :
    geoJacobian ((L.comp V.subtypeL).comp e.toLinearIsometry.toContinuousLinearMap) =
      geoJacobian (L.comp V.subtypeL) := by
  rw [metricPlaneFactor_basis _ (stdOrthonormalBasis ℝ W),
    metricPlaneFactor_basis (L.comp V.subtypeL) ((stdOrthonormalBasis ℝ W).map e)]
  simp only [metricPlaneFactor,ContinuousLinearMap.comp_apply,OrthonormalBasis.map_apply]
  rfl

theorem metricPlaneFactor_composition {A : W →L[ℝ] E} (hA : Function.Injective A)
    {L : E →L[ℝ] F} (hL : Function.Injective L) {T : κ → E}
    (ho : Orthonormal ℝ T) (hs : Submodule.span ℝ (range T) = LinearMap.range A.toLinearMap) :
    geoJacobian (L.comp A) = geoJacobian A * metricPlaneFactor L T := by
  let V := LinearMap.range A.toLinearMap
  have hd : finrank ℝ V = finrank ℝ W := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA
  let e := (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ V) (finCongr hd.symm)
  let J := V.subtypeₗᵢ.comp e.toLinearIsometry
  let R := (e.symm.toLinearEquiv.toLinearMap.comp A.toLinearMap.rangeRestrict).toContinuousLinearMap
  have h : A = J.toContinuousLinearMap.comp R := by
    ext u
    exact (congrArg Subtype.val (e.apply_symm_apply (A.toLinearMap.rangeRestrict u))).symm
  have hi : Function.Injective (L.comp J.toContinuousLinearMap) := hL.comp J.injective
  have hj : geoJacobian (L.comp J.toContinuousLinearMap) = geoJacobian (L.comp V.subtypeL) :=
    metricJacobian_isometric_basis L V e
  have hB : geoJacobian (L.comp J.toContinuousLinearMap) = metricPlaneFactor L T :=
    hj.trans (metricPlaneFactor_span L ho hs).symm
  rw [h,← ContinuousLinearMap.comp_assoc,
    geoJacobian_comp hi,geoJacobian_comp_isometry,hB,mul_comm]

end
end Bogomolov
