import Bogomolov.GeoTanCover
import Mathlib.Algebra.Module.ZLattice.Basic
/-! The exponential kernel spans the real Lie space and is a full
integer lattice. The resulting half-open period cell is a measurable
fundamental domain with positive finite Haar volume. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
noncomputable section
variable {A E J : Type*} [AddCommGroup A] [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem geo_period_span (f : E →+ A) (hf : IsQuotientMap f) :
    Submodule.span ℝ (f.ker : Set E) = ⊤ := by
  apply top_unique
  intro v _
  by_contra hn
  obtain ⟨L,hv,hL⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨u,hu⟩ := hf.surjective.hasRightInverse
  let q := fun a => L (u a)
  have he : q ∘ f = L := by
    funext x
    apply sub_eq_zero.mp
    rw [Function.comp_apply]
    change L (u (f x)) - L x = _
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    apply hL
    refine Submodule.subset_span (show u (f x)-x ∈ f.ker from ?_)
    rw [AddMonoidHom.mem_ker,map_sub,hu _,sub_self]
  have hc : Continuous q := hf.continuous_iff.mpr (by
    rw [he]
    exact L.continuous_of_finiteDimensional)
  have hs : Function.Surjective L := LinearMap.surjective_iff_ne_zero.mpr fun h =>
    hv (by rw [h]; rfl)
  have hq : Function.Surjective q := by
    intro r
    obtain ⟨x,rfl⟩ := hs r
    exact ⟨f x,congrFun he x⟩
  have _ : CompactSpace ℝ := hq.compactSpace hc
  exact not_bddAbove_univ (isCompact_univ (X := ℝ)).bddAbove

theorem geo_period_basis (f : E →+ A) (hf : IsQuotientMap f) (hd : DiscreteTopology f.ker)
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℝ E, f.ker = (Submodule.span ℤ (range b)).toAddSubgroup := by
  let L := f.ker.toIntSubmodule
  have _ : DiscreteTopology L := hd
  have _ : IsZLattice ℝ L := ⟨geo_period_span f hf⟩
  have _ := FiniteDimensional.proper_real E
  let b := (finBasis ℤ L).reindex (finCongr ((ZLattice.rank ℝ L).trans hn))
  refine ⟨b.ofZLatticeBasis ℝ,?_⟩
  rw [b.ofZLatticeBasis_span ℝ]
  exact (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm

omit [FiniteDimensional ℝ E] in
theorem geo_period_domain [MeasurableSpace E] [OpensMeasurableSpace E] [Finite J]
    {Γ : AddSubgroup E} {b : Basis J ℝ E}
    (he : Γ = (Submodule.span ℤ (range b)).toAddSubgroup) (μ : Measure E) :
    IsAddFundamentalDomain Γ (ZSpan.fundamentalDomain b) μ := by
  rw [he]
  exact ZSpan.isAddFundamentalDomain b μ

theorem geo_period_volume [MeasurableSpace E] [BorelSpace E] [Finite J]
    (b : Basis J ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ.real (ZSpan.fundamentalDomain b) := by
  have _ := FiniteDimensional.proper_real E
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

end
end Bogomolov
