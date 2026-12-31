import Bogomolov.ProductRegular
import Bogomolov.ProductDiagonal

/-! On the common regular locus the tangent projection of a product
is the orthogonal direct sum of its factors. -/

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

include hs in
omit [MeasurableSpace E] [BorelSpace E] in
theorem pair_plane_patch {x : E} (hx : geoUniform H e x ∈ geoRegular P S) :
    ∃ (φ : GeoParam (dimension P S) → E) (u : GeoParam (dimension P S)), φ u = x ∧
      ContDiffAt ℝ 1 φ u ∧ (∀ᶠ v in 𝓝 u, φ v ∈ geoPeriodicLift H e S) ∧
      Function.Injective (fderiv ℝ φ u) ∧
      LinearMap.range (fderiv ℝ φ u).toLinearMap = geoLiftPlane H e S x := by
  obtain ⟨C,_,_,h,hc⟩ := geo_complex_patch H e hs hx
  obtain ⟨u,hu,rfl⟩ := hc ⟨h,hx.1⟩
  have hp : ∀ᶠ v in 𝓝 u, C.param v ∈ geoPeriodicLift H e S :=
    Filter.mem_of_superset (C.isOpen.mem_nhds hu) C.inside
  exact ⟨C.param,u,rfl,(C.smooth hu).contDiffAt,hp,C.immersion _ hu,
    geoLift_range H e hs hx (C.smooth hu).differentiableAt hp (geoParam_rank _) (C.immersion _ hu)⟩

include hs in
omit [MeasurableSpace E] [BorelSpace E] in
theorem pair_plane_regular (x y : E)
    (hx : geoUniform H e x ∈ geoRegular P S)
    (hy : geoUniform H e y ∈ geoRegular P S)
    (hz : (geoUniform H e x,geoUniform H e y) ∈ geoRegular (segreSquare P) (S ×ˢ S)) :
    (geoLiftPlane H.squareModel (squareAxes H e) (S ×ˢ S) (WithLp.toLp 2 (x,y))).starProjection =
      pairDiagonal (geoLiftPlane H e S x).starProjection (geoLiftPlane H e S y).starProjection := by
  obtain ⟨f,u,rfl,hf,hf',hi,hu⟩ := pair_plane_patch H e hs hx
  obtain ⟨g,v,rfl,hg,hg',hj,hv⟩ := pair_plane_patch H e hs hy
  let z := WithLp.toLp 2 (u,v)
  have h₁ : geoUniform H.squareModel (squareAxes H e) (pairUp f g z) ∈
      geoRegular (segreSquare P) (S ×ˢ S) := by rw [squareUniform]; exact hz
  have h₂ : ∀ᶠ t in 𝓝 z, pairUp f g t ∈
      geoPeriodicLift H.squareModel (squareAxes H e) (S ×ˢ S) := by
    let L := WithLp.prodContinuousLinearEquiv 2 ℝ (GeoParam (dimension P S)) (GeoParam (dimension P S))
    have h : Tendsto L (𝓝 z) (𝓝 (u,v)) := L.continuous.continuousAt.tendsto
    filter_upwards [h.fst_nhds.eventually hf',h.snd_nhds.eventually hg'] with t hx' hy'
    change geoUniform H.squareModel (squareAxes H e) (pairUp f g t) ∈ S ×ˢ S
    rw [squareUniform]
    exact ⟨hx',hy'⟩
  have h₃ := pairSet_smooth (z := z) hf hg
  have h₄ := pairSet_deriv (z := z) hf hg
  have h₅ : Function.Injective (fderiv ℝ (pairUp f g) z) := by
    rw [h₄]
    exact pairLinear_injective hi hj
  have hd : finrank ℝ (planePair (GeoParam (dimension P S))) =
      2*dimension (segreSquare P) (S ×ˢ S) := by
    rw [dim_segre_square H hs]; exact pairSet_dim (geoParam_rank _)
  have he := geoLift_range H.squareModel (squareAxes H e) (integral_segre_square H hs)
    h₁ (h₃.differentiableAt one_ne_zero) h₂ hd h₅
  rw [h₄] at he
  apply pairDiagonal_projection
  intro w
  rw [← hu,← hv]
  exact he ▸ pairLinear_range (fderiv ℝ f u) (fderiv ℝ g v) w

end
end Bogomolov
