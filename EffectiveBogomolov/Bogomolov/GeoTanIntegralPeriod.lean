import Bogomolov.GeoTanCyclePush

/-! Integral periods of the complex cycle. The signed projection onto
a standard real torus is invariant under translation. On a bounded
test region the periodization is a finite sum of signed densities
that are integer valued. Therefore the constant degree is an integer. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
open scoped Pointwise
noncomputable section

theorem geo_fixed_translates {W : Type*} [NormedAddCommGroup W] [ProperSpace W]
    (Γ : AddSubgroup W) [DiscreteTopology Γ] {S K : Set W}
    (hs : Bornology.IsBounded S) (hk : Bornology.IsBounded K) :
    ∃ t : Finset Γ, ∀ f : W → ℝ, tsupport f ⊆ K → ∀ y ∈ S,
      geoPeriodize Γ f y = ∑ g ∈ t, f (g.val+y) := by
  classical
  have h : ((K-S) ∩ (Γ : Set W)).Finite := Metric.finite_isBounded_inter_isClosed
    DiscreteTopology.isDiscrete (hk.sub hs) AddSubgroup.isClosed_of_discreteTopology
  have h' := h.preimage (Subtype.val_injective (p := fun y => y ∈ Γ)).injOn
  refine ⟨h'.toFinset,fun f hf y hy => tsum_eq_sum fun g hg => ?_⟩
  by_contra hn
  apply hg
  rw [Set.Finite.mem_toFinset]
  exact ⟨Set.mem_sub.mpr ⟨_,hf (subset_tsupport _ hn),y,hy,add_sub_cancel_right g.val y⟩,g.prop⟩

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (O : GeoOrientation D e S) (L : GeoRows (GeoPair (dimension P S)) E)

theorem GeoOrientation.integral_period (hs : IntegralProper P S)
    (hL : GeoIntegralRows (geoPeriods D e) L) : ∃ n : ℤ, (n:ℝ) = O.total L := by
  let W := GeoParam (dimension P S)
  let Γ := geoUnitLattice (geoParamBasis (dimension P S))
  let U := ball (0:W) 1
  let R := geoRowsMap L
  have _ := FiniteDimensional.proper_real W
  have _ : DiscreteTopology Γ := geoUnitLattice_discrete _
  have hR : Bornology.IsBounded (R '' geoCell D e) :=
    R.lipschitzWith.isBounded_image (geoCell_bounded D e)
  obtain ⟨t,ht⟩ := geo_fixed_translates Γ hR (show Bornology.IsBounded U from isBounded_ball)
  let μ := (geoCycleMeasure D e S).restrict (geoCell D e)
  let I := fun (g : ↥t) (f : W → ℝ) => ∫ x, O.jac L x * f (g.val.val + R x) ∂μ
  let C := ∫ x, ‖O.jac L x‖ ∂μ
  have h (g : ↥t) : GeoIntegerDensity volume C (I g) := O.cycle_push L g.val.val hs
  refine (GeoIntegerDensity.tsum h (hasSum_fintype _).summable).constant
    isOpen_ball (show U.Nonempty from ⟨0,mem_ball_self one_pos⟩) (fun f hf hc hf' => ?_)
  rw [← O.average L hs hL hf hc,tsum_fintype]
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  have hi (g : ↥t) (_ : g ∈ Finset.univ) :
      Integrable (fun x => O.jac L x * f (g.val.val + R x)) μ :=
    (O.integrable L hs).mul_bdd (hf.continuous.measurable.comp
      (measurable_const.add R.continuous.measurable)).aestronglyMeasurable (ae_of_all _ fun _ => hB _)
  unfold I
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (geoCell_measurable D e)] with x hx
  rw [ht f hf' (R x) (mem_image_of_mem _ hx),Finset.mul_sum]
  exact Finset.sum_attach t (fun g => O.jac L x * f (g.val + R x))

end
end Bogomolov