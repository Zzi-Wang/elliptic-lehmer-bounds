import Bogomolov.GeoTanAreaVariation

/-! Linear algebra for the zero mean curvature identity. In a
complex tangent plane the term coming from the second derivative
anticommutes with the complex structure, hence has trace zero. -/
namespace Bogomolov
open Set Module Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] {A : W →L[ℝ] E}

def geoTrace (T : W →L[ℝ] W) := LinearMap.trace ℝ W T.toLinearMap

def geoDiv (F : W → W) (x : W) := geoTrace (fderiv ℝ F x)

def geoProjTrace (P : Submodule ℝ E) (L : E →L[ℝ] E) :=
  geoTrace (P.starProjection.comp L)

theorem geoProjTrace_range (ha : Function.Injective A) (L : E →L[ℝ] E) :
    geoProjTrace (LinearMap.range A.toLinearMap) L = geoTrace ((geoPseudo A).comp (L.comp A)) := by
  unfold geoProjTrace geoTrace
  rw [geoPseudo_projection ha,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.trace_comp_comm']
  rfl

theorem geo_trace_anticomm {W : Type*} [AddCommGroup W] [Module ℝ W] (J T : W →ₗ[ℝ] W)
    (hs : ∀ v, J (J v) = -v) (ha : ∀ v, T (J v) = -J (T v)) :
    LinearMap.trace ℝ W T = 0 := by
  have he : J * T * J = T := by
    apply LinearMap.ext
    intro v
    change J (T (J v)) = _
    rw [ha,map_neg,hs,neg_neg]
  have he' : J * J * T = -T := by
    apply LinearMap.ext
    intro v
    exact hs _
  have h := LinearMap.trace_mul_cycle ℝ J T J
  rw [he,he',map_neg] at h
  exact eq_zero_of_neg_eq h.symm

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem geo_shape_trace (ha : Function.Injective A) (J : W →ₗ[ℝ] W)
    (hs : ∀ v, J (J v) = -v) (hm : ∀ v w, ⟪A (J v), A (J w)⟫ = ⟪A v,A w⟫)
    (T : W →ₗ[ℝ] W)
    (ht : ∀ v w, ⟪A (T (J v)), A (J w)⟫ = -⟪A (T v),A w⟫) :
    LinearMap.trace ℝ W T = 0 := by
  refine geo_trace_anticomm J T hs fun v => ?_
  let u := T (J v) + J (T v)
  have he (w : W) : ⟪A u,A (J w)⟫ = 0 := by
    unfold u
    rw [map_add,inner_add_left,ht,hm,neg_add_cancel]
  have hz := he (-J u)
  rw [map_neg,hs,neg_neg,inner_self_eq_zero] at hz
  exact eq_neg_of_add_eq_zero_left (ha (hz.trans (map_zero _).symm))

theorem geo_div_smul {j : W → ℝ} {F : W → W} {x : W}
    (hj : DifferentiableAt ℝ j x) (hf : DifferentiableAt ℝ F x) :
    geoDiv (fun y => j y • F y) x =
      j x * geoDiv F x + fderiv ℝ j x (F x) := by
  have he : fderiv ℝ (fun y => j y • F y) x =
      j x • fderiv ℝ F x + (fderiv ℝ j x).smulRight (F x) :=
    (hj.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  unfold geoDiv geoTrace
  rw [he,ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,
    map_add,map_smul,smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ j x).toLinearMap (F x))

end
end Bogomolov