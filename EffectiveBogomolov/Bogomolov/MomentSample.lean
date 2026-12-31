import Bogomolov.MomentLaplacian

/-! Identification of the three intrinsic geometric moments with
their expressions in a measured tangent frame. -/

open Set Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Fintype κ]
    (M : TorusSample E E ι κ) {f : E → ℝ}

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}
    (hρ : M.ρ = geoProb H e S)
    (hp : ∀ᵐ x ∂M.ρ, M.p x = x)
    (ht : ∀ᵐ x ∂M.ρ, M.plane x = geoLiftPlane H e S x)

include hρ hp in
theorem metricMean_sample (f : E → ℝ) :
    metricMean H e S f = ∫ x, f (M.p x) ∂M.ρ := by
  rw [metricMean,← hρ]
  exact integral_congr_ae (hp.mono fun _ h => congrArg f h.symm)

include hρ hp ht in
theorem metricProjection_sample (f : E → ℝ) :
    metricProjection H e S f = M.moment f := by
  rw [metricProjection,← hρ,TorusSample.moment]
  apply integral_congr_ae
  filter_upwards [hp,ht,M.ortho] with x hx he ho
  have h : (geoLiftPlane H e S x).starProjection = pairProjection (M.T x) :=
    ContinuousLinearMap.ext fun y => pairProjection_star ho he y
  rw [hx,h]

include hρ hp ht in
theorem metricLaplacian_sample (hf : Trig M.periods f) :
    metricLaplacian H e S f = -∫ x, tangentSq M.T M.p f x ∂M.ρ := by
  rw [metricLaplacian,← hρ,← M.laplacian_energy hf]
  apply integral_congr_ae
  filter_upwards [hp,ht,M.ortho] with x hx he ho
  rw [M.moment_laplace hf ho,hx,he]
  rfl

end
end Bogomolov
