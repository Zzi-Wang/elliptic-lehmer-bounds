import Bogomolov.ProductArea

/-! Volume under a polarized re-embedding of a product cycle. -/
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
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂geoProb H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)
    {J : Type*} [Fintype J] [DecidableEq J] {P' : A × A → J → ℂ}
    (G : PolarizedModel P')
    (b : geoLie G.toKummerPresentation ≃ₗ[ℝ] F)
    (L : planePair E ≃L[ℝ] F)
    (hL : ∀ z, geoUniform G b (L z) =
      (geoUniform H e z.ofLp.1,geoUniform H e z.ofLp.2))
    (hd : dimension P' (S ×ˢ S) = 2*dimension P S)

include hd hL in
theorem pairCycle_cell :
    let B := geoCell H e ∩ geoPeriodicLift H e S
    geoCycleMeasure G b (S ×ˢ S) (geoCell G b) =
      geoArea F (2*(2*dimension P S)) (L '' pairSet B B) := by
  have : Countable (geoPeriods G b) := geoPeriods_countable G b
  have _ := geoCycle_periodic G b (S ×ˢ S)
  have hm : MeasurableSet (L '' pairSet (geoCell H e) (geoCell H e)) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image'
      (pairSet_measurable (geoCell_measurable H e) (geoCell_measurable H e))
  have he : geoPeriodicLift H.squareModel (squareAxes H e) (S ×ˢ S) =
      L ⁻¹' geoPeriodicLift G b (S ×ˢ S) := by
    ext z
    simp only [geoPeriodicLift,mem_preimage,squareUniform,hL]
  dsimp only
  rw [(geoCycle_cell G b (S ×ˢ S)).measure_eq
    (pairCell_domain H e L (geoUniform G b) hL _),
    geoCycleMeasure,Measure.restrict_apply hm,hd,pairSet_lift,he,Set.image_inter_preimage]

include hs hm ho hT hd hL in
theorem pairCurve_mass (hr : dimension P S = 1) :
    geoMass G b (S ×ˢ S) = 2*(geoMass H e S)^2 *
      ∫ z, pairDensity L T z ∂(geoProb H e S).prod (geoProb H e S) := by
  have h := pairCycle_area_real H e hs hm ho hT L
  dsimp only at h
  rw [Measure.real_def,← pairCycle_cell H e G b L hL hd] at h
  rw [geoMass,Measure.real_def,h,geoMass,hd,hr]
  norm_num [Nat.factorial]
  ring

end
end Bogomolov
