import Bogomolov.GeoTanPeriodize
import Bogomolov.GeoTanAverageTest
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Averaging smooth test functions over a unit lattice cube.
The periodization of a compactly supported test integrates to its
full Euclidean integral, independently of the shift. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
noncomputable section
variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (b : OrthonormalBasis ι ℝ W)

def geoUnitLattice := (Submodule.span ℤ (range b.toBasis)).toAddSubgroup

def geoUnitCell := ZSpan.fundamentalDomain b.toBasis

omit [FiniteDimensional ℝ W] in
theorem geoUnitLattice_discrete : DiscreteTopology (geoUnitLattice b) := by
  exact inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range b.toBasis)))

omit [FiniteDimensional ℝ W] in
theorem geoUnitLattice_countable : Countable (geoUnitLattice b) := by
  exact inferInstanceAs (Countable (Submodule.span ℤ (range b.toBasis)))

omit [FiniteDimensional ℝ W] in
theorem geoUnitCell_rep (x : W) : ∃ g : geoUnitLattice b, g.val+x ∈ geoUnitCell b :=
  (ZSpan.exist_unique_vadd_mem_fundamentalDomain b.toBasis x).exists

theorem geo_lattice_bound {F : Type*} [NormedAddCommGroup F]
    {f : W → F} (hf : Continuous f)
    (hp : ∀ g : geoUnitLattice b, ∀ x, f (g.val+x) = f x) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  have _ := FiniteDimensional.proper_real W
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded b.toBasis).isCompact_closure
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨g,hg⟩ := geoUnitCell_rep b x
  rw [← hp g x]
  exact hC _ (subset_closure hg)

theorem geo_lattice_derivative_bound {f : W → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ g : geoUnitLattice b, ∀ x, f (g.val+x) = f x) :
    ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  apply geo_lattice_bound b (hf.continuous_fderiv one_ne_zero)
  intro g x
  have h : HasFDerivAt f (fderiv ℝ f (g.val+x)) x := by
    have h' : HasFDerivAt (fun y => f (g.val+y)) (fderiv ℝ f (g.val+x)) x :=
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_add g.val)
    rwa [show (fun y => f (g.val+y)) = f from funext (hp g)] at h'
  exact h.fderiv.symm

variable [MeasurableSpace W] [BorelSpace W]

theorem geoUnitCell_probability : IsProbabilityMeasure (volume.restrict (geoUnitCell b)) := by
  constructor
  rw [Measure.restrict_apply_univ,geoUnitCell,measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume),OrthonormalBasis.coe_toBasis]
  exact b.volume_parallelepiped

theorem geoPeriodize_integral {f : W → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ x in geoUnitCell b, geoPeriodize (geoUnitLattice b) f x = ∫ x, f x := by
  have _ := geoUnitLattice_discrete b
  have _ := geoUnitLattice_countable b
  have hd : IsAddFundamentalDomain (geoUnitLattice b) (geoUnitCell b) volume :=
    geo_period_domain rfl volume
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hc
  obtain ⟨t,h,he⟩ := geoPeriodize_local (geoUnitLattice b)
    (show Bornology.IsBounded (geoUnitCell b) from ZSpan.fundamentalDomain_isBounded _) hc
  have hm := ZSpan.fundamentalDomain_measurableSet b.toBasis
  have hz (g : geoUnitLattice b) (hg : g ∉ t) :
      ∫ x in geoUnitCell b, f (g +ᵥ x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact (notMem_tsupport_iff_eventuallyEq.mp (h x hx g hg)).self_of_nhds
  have ht (g : geoUnitLattice b) (_ : g ∈ t) :
      IntegrableOn (fun x => f (g +ᵥ x)) (geoUnitCell b) :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hi).integrableOn
  rw [hd.integral_eq_tsum'' _ hi,tsum_eq_sum hz,← integral_finsetSum t ht]
  exact setIntegral_congr_fun hm fun x hx => (he x hx).self_of_nhds

theorem geoPeriodize_shift_integral {f : W → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (y : W) : ∫ x in geoUnitCell b, geoPeriodize (geoUnitLattice b) f (x+y) = ∫ x, f x := by
  let g := fun x => f (x+y)
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hgc : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.addRight y)
  refine Eq.trans ?_ ((geoPeriodize_integral b hg hgc).trans (integral_add_right_eq_self f y))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact tsum_congr fun z : geoUnitLattice b => congrArg f (add_assoc z.val x y).symm

end
end Bogomolov