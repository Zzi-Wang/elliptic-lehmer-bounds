import Bogomolov.ProductMeasure
import Bogomolov.ProductPlanes
import Bogomolov.GeoTanPLTarget

/-! Exact disintegration of the mixed current on a product. -/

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
theorem pair_plane_ae :
    ∀ᵐ z ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S),
    (geoLiftPlane H.squareModel (squareAxes H e) (S ×ˢ S) (WithLp.toLp 2 z)).starProjection =
      pairDiagonal (geoLiftPlane H e S z.1).starProjection (geoLiftPlane H e S z.2).starProjection := by
  have _ := metricCellMeasure_finite H e hs
  have hp := geoCycle_regular_ae H.squareModel (squareAxes H e) (integral_segre_square H hs)
  have hp' := ae_restrict_of_ae (s := pairSet (geoCell H e) (geoCell H e)) hp
  rw [pairCell_measure H e hs] at hp'
  have hm : Measurable (@WithLp.toLp 2 (E × E)) := (MeasurableEquiv.toLp 2 (E × E)).measurable
  have hu := ae_of_ae_map hm.aemeasurable hp'
  have hx : ∀ᵐ x ∂metricCellMeasure H e S, geoUniform H e x ∈ geoRegularOpen P S :=
    ae_restrict_of_ae (geoCycle_regular_ae H e hs)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hx,hu] with z h₁ h₂ h₃
  rw [squareUniform] at h₃
  exact pair_plane_regular H e hs z.1 z.2 (geoRegularOpen_subset _ _ h₁)
    (geoRegularOpen_subset _ _ h₂) (geoRegularOpen_subset _ _ h₃)

include hs in
theorem pairCell_periodic_integral (f : planePair E → ℝ)
    (hf : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ x, f (g+x) = f x) :
    ∫ y, f y ∂metricCellMeasure H.squareModel (squareAxes H e) (S ×ˢ S) =
      ∫ z, f (WithLp.toLp 2 z) ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S) := by
  have : Countable (geoPeriods H.squareModel (squareAxes H e)) := geoPeriods_countable _ _
  have _ := geoCycle_periodic H.squareModel (squareAxes H e) (S ×ˢ S)
  have hu := pairCell_domain H e (ContinuousLinearEquiv.refl ℝ (planePair E))
    (geoUniform H.squareModel (squareAxes H e)) (squareUniform H e)
    (geoCycleMeasure H.squareModel (squareAxes H e) (S ×ˢ S))
  rw [show (⇑(ContinuousLinearEquiv.refl ℝ (planePair E))) = id from rfl,image_id] at hu
  have hu' : IsAddFundamentalDomain (geoPeriods H.squareModel (squareAxes H e))
      (pairSet (geoCell H e) (geoCell H e))
      (geoCycleMeasure H.squareModel (squareAxes H e) (S ×ˢ S)) := hu
  have hm : MeasurableEmbedding (@WithLp.toLp 2 (E × E)) :=
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding
  rw [metricCellMeasure,(geoCycle_cell _ _ _).setIntegral_eq hu'
    (f := f) (fun g => hf _ g.prop),pairCell_measure H e hs,hm.integral_map]

include hs in
theorem pairMixedMoment (L : Module.End ℝ (planePair E))
    (G : planePair E → planePair E →L[ℝ] planePair E)
    (hp : ∀ g ∈ geoPeriods H.squareModel (squareAxes H e), ∀ x, G (g+x) = G x) :
    geoMixedMoment H.squareModel (squareAxes H e) (S ×ˢ S) L G =
      ∫ z, geoMixedWeight L
        (pairDiagonal (geoLiftPlane H e S z.1).starProjection
          (geoLiftPlane H e S z.2).starProjection) (G (WithLp.toLp 2 z))
        ∂(metricCellMeasure H e S).prod (metricCellMeasure H e S) := by
  rw [geoMixedMoment,pairCell_periodic_integral H e hs]
  · apply integral_congr_ae
    filter_upwards [pair_plane_ae H e hs] with z hz
    rw [hz]
  · intro g hg x
    change geoUniform H.squareModel (squareAxes H e) g = 0 at hg
    simp only [geoLiftPlane,map_add,hg,zero_add,hp g hg]

end
end Bogomolov
