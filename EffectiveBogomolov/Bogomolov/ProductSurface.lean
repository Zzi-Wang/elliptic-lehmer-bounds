import Bogomolov.ProductGram
import Bogomolov.ProductMass

/-! The surface volume of the square of an integral curve depends only
on its real mean tangent projection and the two blocks of the metric. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S)
    (he : GeoHermitian H.toKummerPresentation e)

omit [DecidableEq I] [Fintype I] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
include he in
theorem pair_orientation_exists :
    ∃ J : E ≃ₗᵢ[ℝ] E, ∀ x, J x = geoImag H.toKummerPresentation e x := by
  let U : E →ₗᵢ[ℝ] E := { geoImag H.toKummerPresentation e with
    norm_map' := fun v => (he (e.symm v)).trans (congrArg norm (e.apply_symm_apply _)) }
  have h : Function.Surjective U := by
    intro x
    exact ⟨U (-x),(geoImag_square _ _ _).trans (neg_neg x)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U h,fun _ => rfl⟩

variable {J : Type*} [Fintype J] [DecidableEq J] {P' : A × A → J → ℂ}
    (G : PolarizedModel P') (b : geoLie G.toKummerPresentation ≃ₗ[ℝ] F)
    (L : planePair E ≃L[ℝ] F)
    (hL : ∀ z, geoUniform G b (L z) =
      (geoUniform H e z.ofLp.1,geoUniform H e z.ofLp.2))
    (hdim : dimension P' (S ×ˢ S) = 2*dimension P S)
    {D C : Module.End ℝ E}

include hL hdim in
theorem pairCurve_gram (hr : dimension P S = 1)
    (hD : D.IsSymmetric) (hC : C.IsSymmetric)
    (hd : ∀ x, D (geoImag H.toKummerPresentation e x) = geoImag H.toKummerPresentation e (D x))
    (hc : ∀ x, C (geoImag H.toKummerPresentation e x) = geoImag H.toKummerPresentation e (C x))
    (h : PairMetric L D C) :
    geoMass G b (S ×ˢ S) =
      2*(geoMass H e S)^2 * arithSurfaceGram (geoSample H e he hs).mean D C := by
  obtain ⟨j,hj⟩ := pair_orientation_exists H e he
  obtain ⟨O⟩ := geo_orientation H e j hj hs
  have _ := geoProb_probability H e hs
  have hp : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (O.frame x) ∧
      Submodule.span ℝ (range (O.frame x)) = geoLiftPlane H e S x := geoProb_ae H e hs O.basis
  rw [pairCurve_mass H e hs O.frame_measurable (hp.mono fun _ h => h.1)
    (hp.mono fun _ h => h.2) G b L hL hdim hr,
    ← pairForm_integral D C H e he hs O.frame_measurable hp]
  apply congrArg (2*(geoMass H e S)^2 * ·)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with z hz
  exact PairMetric.factor O.J O.square hD hC (fun x => by rw [O.complex,hd,O.complex])
    (fun x => by rw [O.complex,hc,O.complex]) h hr (O.T z.1) (O.T z.2) hz.1

end
end Bogomolov
