import Bogomolov.GeoTanDetDerivative

/-! The left inverse of an injective parametrization differential
and the orthogonal projection onto its image. Both depend smoothly
on the differential wherever it remains injective. -/
namespace Bogomolov
open Set Module Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] {A : W →L[ℝ] E}

def geoGramOp (A : W →L[ℝ] E) := (ContinuousLinearMap.adjoint A).comp A

def geoPseudo (A : W →L[ℝ] E) : E →L[ℝ] W :=
  (Ring.inverse (geoGramOp A)).comp (ContinuousLinearMap.adjoint A)

theorem geoGramOp_unit (ha : Function.Injective A) : IsUnit (geoGramOp A) := by
  have hi : Function.Injective (geoGramOp A) := A.adjoint_comp_self_injective_iff.mpr ha
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi,(LinearMap.injective_iff_surjective (f := (geoGramOp A).toLinearMap)).mp hi⟩

theorem geoPseudo_left (ha : Function.Injective A) (x : W) : geoPseudo A (A x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (geoGramOp_unit ha)) x

theorem geoPseudo_equation (ha : Function.Injective A) (y : E) :
    geoGramOp A (geoPseudo A y) = ContinuousLinearMap.adjoint A y :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (geoGramOp_unit ha))
    (ContinuousLinearMap.adjoint A y)

theorem geoPseudo_inner (ha : Function.Injective A) (y : E) (x : W) :
    ⟪A (geoPseudo A y), A x⟫ = ⟪y,A x⟫ := by
  have h := congrArg (fun v => ⟪v,x⟫) (geoPseudo_equation ha y)
  unfold geoGramOp at h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left] at h
  exact h

theorem geoPseudo_projection (ha : Function.Injective A) :
    (LinearMap.range A.toLinearMap).starProjection = A.comp (geoPseudo A) := by
  apply ContinuousLinearMap.ext
  intro y
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨geoPseudo A y,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact (inner_sub_left y _ (A x)).trans (sub_eq_zero.mpr (geoPseudo_inner ha y x).symm)

theorem geoGramOp_smooth {n : ℕ∞ω} : ContDiff ℝ n (geoGramOp (W := W) (E := E)) := by
  have hc : ContDiff ℝ n (ContinuousLinearMap.adjoint :
      (W →L[ℝ] E) → (E →L[ℝ] W)) := by
    let D : (W →L[ℝ] E) →L[ℝ] E →L[ℝ] W :=
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    exact D.contDiff
  exact hc.clm_comp contDiff_id

theorem geoPseudo_smooth {n : ℕ∞ω} (ha : Function.Injective A) :
    ContDiffAt ℝ n geoPseudo A := by
  have hi : ContDiffAt ℝ n Ring.inverse (geoGramOp A) :=
    contDiffAt_ringInverse ℝ (geoGramOp_unit ha).unit
  let D : (W →L[ℝ] E) →L[ℝ] E →L[ℝ] W :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (hi.comp A geoGramOp_smooth.contDiffAt).clm_comp D.contDiff.contDiffAt

theorem geo_injective_open (ha : Function.Injective A) :
    ∀ᶠ B : W →L[ℝ] E in 𝓝 A, Function.Injective B := by
  have ht := (geoGramOp_smooth (n := 1)).continuous.continuousAt (x := A)
  have he : ∀ᶠ B in 𝓝 A, IsUnit (geoGramOp B) :=
    ht.tendsto.eventually (Units.isOpen.eventually_mem (geoGramOp_unit ha))
  filter_upwards [he] with B hb
  exact B.adjoint_comp_self_injective_iff.mp (ContinuousLinearMap.isUnit_iff_bijective.mp hb).1

end
end Bogomolov