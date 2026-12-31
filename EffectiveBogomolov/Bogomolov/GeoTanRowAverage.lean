import Bogomolov.GeoTanOrientedStokes
import Bogomolov.GeoTanLatticeAverage

/-! The oriented pushforward of the cycle under integral covectors
acts on periodic tests by a constant multiple of Haar integration.
Compact tests in the target are periodized over the unit lattice. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ}

def GeoIntegralRows (Γ : AddSubgroup E) (L : GeoRows ι E) : Prop :=
  ∀ i, ∀ z ∈ Γ, ∃ a : ℤ, L i z = (a:ℝ)

omit [FiniteDimensional ℝ E] in
theorem geoRowsMap_integer {Γ : AddSubgroup E} {L : GeoRows (GeoPair d) E}
    (hL : GeoIntegralRows Γ L) {x} (hx : x ∈ Γ) :
    geoRowsMap L x ∈ geoUnitLattice (geoParamBasis d) := by
  rw [geoRowsMap_apply]
  apply AddSubgroup.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hL i _ hx
  rw [ha,Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (Submodule.subset_span (mem_range_self i)) _

variable [MeasurableSpace E] [BorelSpace E]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S) (L : GeoRows (GeoPair (dimension P S)) E)

def GeoOrientation.total := ∫ x in geoCell D e, O.jac L x ∂geoCycleMeasure D e S

theorem GeoOrientation.integrable (hs : IntegralProper P S) :
    IntegrableOn (O.jac L) (geoCell D e) (geoCycleMeasure D e S) := by
  have _ : IsFiniteMeasure ((geoCycleMeasure D e S).restrict (geoCell D e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (geoCycle_cell_finite D e hs)⟩
  exact Integrable.of_bound (O.jac_measurable L).aestronglyMeasurable _
    (ae_restrict_of_ae (O.jac_bound L))

theorem GeoOrientation.derivative (hs : IntegralProper P S)
    (hL : GeoIntegralRows (geoPeriods D e) L)
    {f : GeoParam (dimension P S) → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ g : geoUnitLattice (geoParamBasis _), ∀ z, f (g.val+z) = f z)
    (a : GeoParam (dimension P S)) (i : GeoPair (dimension P S)) :
    ∫ x in geoCell D e, O.jac L x * fderiv ℝ f (a + geoRowsMap L x)
      (geoParamBasis _ i) ∂geoCycleMeasure D e S = 0 := by
  let q := geoRowsMap L
  let g := fun x => f (a + q x)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add q.contDiff)
  have hgp (v : geoPeriods D e) (x : E) : g (v.val+x) = g x := by
    unfold g
    rw [map_add,add_left_comm a]
    exact hp ⟨_,geoRowsMap_integer hL v.prop⟩ _
  refine Eq.trans ?_ (O.period_stokes L i hs hg hgp)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : HasFDerivAt g ((fderiv ℝ f (a+q x)).comp q) x :=
    (hf.differentiable one_ne_zero (a+q x)).hasFDerivAt.comp x (q.hasFDerivAt.const_add a)
  dsimp only
  rw [hd.fderiv,geoRowTest_chain,mul_comm]
  rfl

theorem GeoOrientation.average (hs : IntegralProper P S)
    (hL : GeoIntegralRows (geoPeriods D e) L)
    {f : GeoParam (dimension P S) → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ x in geoCell D e, O.jac L x *
      geoPeriodize (geoUnitLattice (geoParamBasis _)) f (geoRowsMap L x) ∂geoCycleMeasure D e S =
        O.total L * ∫ y, f y := by
  let b := geoParamBasis (dimension P S)
  let g := geoPeriodize (geoUnitLattice b) f
  have _ := geoUnitLattice_discrete b
  have _ := geoUnitCell_probability b
  have _ : IsFiniteMeasure ((geoCycleMeasure D e S).restrict (geoCell D e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (geoCycle_cell_finite D e hs)⟩
  have hg : ContDiff ℝ 1 g := geoPeriodize_smooth _ hf hc
  have hp (v : geoUnitLattice b) (z) : g (v.val+z) = g z := geoPeriodize_periodic _ _ v z
  obtain ⟨B,hB⟩ := geo_lattice_bound b hg.continuous hp
  obtain ⟨C,hC⟩ := geo_lattice_derivative_bound b hg hp
  have hi := O.integrable L hs
  have hm := (geoRowsMap L).continuous.measurable
  exact geo_translate_average (ν := volume.restrict (geoUnitCell b)) hi hm hg.continuous hB
    (geo_translate_constant b.toBasis hi hm hg hB hC (O.derivative L hs hL hg hp))
    (geoPeriodize_shift_integral b hf.continuous hc)

end
end Bogomolov