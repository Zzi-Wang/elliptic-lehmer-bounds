import Bogomolov.GeoTanPLOuterBall

/-! Averaging translated radial tests. Compactness of the set of
centres permits differentiation using the pushforward under x-z. -/
namespace Bogomolov
open Set Filter Metric MeasureTheory Topology
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {κ σ : Measure E} {K : Set E} {w : E → ℝ}

def geoWeight (σ : Measure E) (w : E → ℝ) : Measure E :=
  σ.withDensity (fun x => ENNReal.ofReal (w x))

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem geoWeight_integral (hw : AEStronglyMeasurable w σ) (hp : 0 ≤ᵐ[σ] w)
    (f : E → ℝ) : ∫ x, f x ∂geoWeight σ w = ∫ x, w x * f x ∂σ := by
  rw [geoWeight,integral_withDensity_eq_integral_toReal_smul₀
    hw.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hp.mono fun x hx => by dsimp only; rw [ENNReal.toReal_ofReal hx,smul_eq_mul])

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem geoWeight_integrable (hw : AEStronglyMeasurable w σ) (hp : 0 ≤ᵐ[σ] w)
    {f : E → ℝ} (hi : Integrable f (geoWeight σ w)) :
    Integrable (fun x => w x * f x) σ := by
  have h := (integrable_withDensity_iff_integrable_smul₀'
    hw.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  exact h.congr (hp.mono fun x hx => by dsimp only; rw [ENNReal.toReal_ofReal hx,smul_eq_mul])

theorem geoWeight_locally_finite (hw : LocallyIntegrable w σ) (hp : 0 ≤ᵐ[σ] w) :
    IsFiniteMeasureOnCompacts (geoWeight σ w) := by
  constructor
  intro L hL
  rw [geoWeight,withDensity_apply _ hL.measurableSet]
  have h := hw.integrableOn_isCompact hL
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    h.aestronglyMeasurable (ae_restrict_of_ae hp)).mpr h)

variable [SecondCountableTopology E] [IsFiniteMeasure κ] [IsFiniteMeasureOnCompacts σ]

def geoDifference (κ σ : Measure E) : Measure E :=
  (κ.prod σ).map (fun p => p.2-p.1)

theorem geoDifference_finite [SigmaFinite σ] (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K) :
    IsFiniteMeasureOnCompacts (geoDifference κ σ) := by
  constructor
  intro L hL
  let U := (fun p : E × E => p.1+p.2) '' (L ×ˢ K)
  have hu : IsCompact U := (hL.prod hK).image (by fun_prop)
  rw [geoDifference,Measure.map_apply (by fun_prop) hL.measurableSet]
  have h : (fun p : E × E => p.2-p.1) ⁻¹' L ≤ᵐ[κ.prod σ] univ ×ˢ U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ] with p hp
    exact fun he => ⟨mem_univ _,(p.2-p.1,p.1),⟨he,hp⟩,sub_add_cancel _ _⟩
  refine (measure_mono_ae h).trans_lt ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) hu.measure_lt_top

omit [IsFiniteMeasureOnCompacts σ] in
theorem geoDifference_average [SigmaFinite σ] {f : E → ℝ} (hi : Integrable f (geoDifference κ σ)) :
    Integrable (fun z => ∫ y, f (y-z) ∂σ) κ ∧
    (∫ z, ∫ y, f (y-z) ∂σ ∂κ) = ∫ x, f x ∂geoDifference κ σ ∧
    (∫ z, ∫ y, f (y-z) ∂σ ∂κ) = ∫ y, ∫ z, f (y-z) ∂κ ∂σ := by
  let g (z y : E) := f (y-z)
  have hm : Measurable (fun p : E × E => p.2-p.1) := by fun_prop
  have h : Integrable (Function.uncurry g) (κ.prod σ) :=
    (integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mp hi
  refine ⟨h.integral_prod_left,?_,integral_integral_swap h⟩
  rw [geoDifference,integral_map hm.aemeasurable hi.aestronglyMeasurable]
  exact (integral_prod _ h).symm

end
end Bogomolov