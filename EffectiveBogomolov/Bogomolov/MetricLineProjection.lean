import Bogomolov.MetricMixedBlocks
import Bogomolov.ProductSurface

/-! Compression of a Hermitian endomorphism to one complex tangent
line. The normalization uses the trace over the underlying real
space, hence the factor one half. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def MetricLinePlane (X : E →L[ℝ] E) (D : Module.End ℝ E) : Prop :=
  X.toLinearMap.IsSymmetric ∧ trace ℝ E X.toLinearMap = 2 ∧
    X.toLinearMap * D * X.toLinearMap =
      (trace ℝ E (X.toLinearMap * D) / 2) • X.toLinearMap

theorem metricGram_symmetric (V : Module.End ℝ E) : (adjoint V * V).IsSymmetric := by
  intro x y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,adjoint_inner_left,adjoint_inner_right]

theorem metricPadded_symmetric (V : Module.End ℝ E) (W : SquareWeights) :
    (arithPadded (adjoint V * V) W.b W.l).IsSymmetric := by
  intro x y
  simp only [arithPadded,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [metricGram_symmetric V x y]

theorem metricSigned_symmetric (V : Module.End ℝ E) (σ : Bool) (a : ℕ) :
    (arithSigned σ (adjoint V * V) a).IsSymmetric := by
  intro x y
  cases σ <;> simp only [arithSigned,Bool.false_eq_true,↓reduceIte,LinearMap.smul_apply,
    LinearMap.neg_apply,inner_neg_left,inner_neg_right,real_inner_smul_left,
    real_inner_smul_right,metricGram_symmetric V x y]

variable (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ z, J (J z) = -z)

omit [FiniteDimensional ℝ E] in
theorem metricPairProjection (u : Fin 1 → E) (x : E) :
    pairProjection (geoPairFrame J u) x = ⟪u 0,x⟫ • u 0 + ⟪J (u 0),x⟫ • J (u 0) := by
  rw [pairProjection_apply,Fintype.sum_sum_type,Fin.sum_univ_one,Fin.sum_univ_one]
  rfl

variable {D : Module.End ℝ E} (hd : D.IsSymmetric) (hc : ∀ x, D (J x) = J (D x))

include hJ hd hc in
theorem metricPairProjection_compress (u : Fin 1 → E) :
    let X := pairProjection (geoPairFrame J u)
    X.toLinearMap * D * X.toLinearMap =
      (trace ℝ E (X.toLinearMap * D) / 2) • X.toLinearMap := by
  let X := pairProjection (geoPairFrame J u)
  have h₀ : trace ℝ E (X.toLinearMap*D) / 2 = ⟪u 0,D (u 0)⟫ := by
    rw [pairProjection_trace,Fintype.sum_sum_type,Fin.sum_univ_one,Fin.sum_univ_one]
    change (⟪u 0,D (u 0)⟫ + ⟪J (u 0),D (J (u 0))⟫) / 2 = _
    rw [pair_JJ J hc,add_self_div_two]
  have h₁ := pair_Jorth J hJ hd hc (u 0)
  have h₂ : ⟪J (u 0),D (u 0)⟫ = 0 := by rw [← hd,real_inner_comm]; exact h₁
  apply LinearMap.ext
  intro x
  change X (D (X x)) = (trace ℝ E (X.toLinearMap*D) / 2) • X x
  rw [h₀]
  unfold X
  rw [metricPairProjection,metricPairProjection,map_add,map_smul,map_smul,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,pair_JJ J hc,h₁,h₂,mul_zero,
    mul_zero,add_zero,zero_add,smul_add,smul_smul,smul_smul,mul_comm ⟪u 0,x⟫,
    mul_comm ⟪J (u 0),x⟫]

include hJ hd hc in
theorem metricLinePlane_frame {n : ℕ} (hn : n = 1) (u : Fin n → E) (V : Submodule ℝ E)
    (ho : Orthonormal ℝ (geoPairFrame J u))
    (hs : Submodule.span ℝ (range (geoPairFrame J u)) = V) :
    MetricLinePlane V.starProjection D := by
  subst n
  have he : V.starProjection = pairProjection (geoPairFrame J u) :=
    ContinuousLinearMap.ext (pairProjection_star ho hs)
  refine ⟨V.starProjection_isSymmetric,?_,?_⟩
  · rw [he,← mul_one (pairProjection _).toLinearMap,pairProjection_trace]
    simp only [one_apply_eq_self,real_inner_self_eq_norm_sq,ho.norm_eq_one,one_pow]
    simp [GeoPair]
  · rw [he]
    exact metricPairProjection_compress J hJ hd hc u


theorem metricPadded_complex {V : Module.End ℝ E} (hV : ∀ x, V (J x) = J (V x))
    (W : SquareWeights) (x : E) :
    arithPadded (adjoint V * V) W.b W.l (J x) =
      J (arithPadded (adjoint V * V) W.b W.l x) := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨y,rfl⟩ := J.surjective y
  rw [J.inner_map_map]
  simp only [arithPadded,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    mul_apply_eq_comp,inner_add_right,real_inner_smul_right,adjoint_inner_right,hV,
    J.inner_map_map]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e)
    {S : Set A} (hs : IntegralProper P S) (hr : dimension P S = 1)
    {V : Module.End ℝ E}
    (hV : ∀ x, V (geoImag H.toKummerPresentation e x) = geoImag H.toKummerPresentation e (V x))

include he hs hr hV in
theorem metricLinePlane_ae (W : SquareWeights) :
    ∀ᵐ x ∂geoProb H e S, MetricLinePlane (geoLiftPlane H e S x).starProjection
      (arithPadded (adjoint V * V) W.b W.l) := by
  obtain ⟨j,hj⟩ := pair_orientation_exists H e he
  obtain ⟨O⟩ := geo_orientation H e j hj hs
  have hJ : ∀ x, V (O.J x) = O.J (V x) := fun x => by rw [O.complex,hV,O.complex]
  filter_upwards [geoProb_ae H e hs O.basis] with x hx
  exact metricLinePlane_frame O.J O.square (metricPadded_symmetric V W)
    (metricPadded_complex O.J hJ W) hr (O.T x) _ hx.1 hx.2

end
end Bogomolov
