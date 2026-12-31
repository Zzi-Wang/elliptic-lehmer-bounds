import Bogomolov.GeoTanPeriodize
import Bogomolov.GeoTanEuclidean
import Bogomolov.GeoTanWeightedMono

/-! The integral on any injectively lifted ball is bounded by one
period integral. The injectivity radius is uniform in the centre. -/
namespace Bogomolov
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem geoUniform_injective_radius {I A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → ℂ} (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : E, InjOn (geoUniform D e) (ball z r) := by
  let _ := geoTopology D.toKummerPresentation
  obtain ⟨p,hp,he⟩ := (geoUniform_covering D e).isLocalHomeomorph 0
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (p.open_source.mem_nhds hp)
  have hi : InjOn (geoUniform D e) (ball 0 r) := by rw [he]; exact p.injOn.mono hs
  refine ⟨r,hr,fun z x hx y hy h => ?_⟩
  suffices heq : x-z = y-z from sub_left_inj.mp heq
  apply hi
  · rwa [mem_ball_zero_iff,← dist_eq_norm]
  · rwa [mem_ball_zero_iff,← dist_eq_norm]
  · rw [map_sub,map_sub,h]

variable [MeasurableSpace E] [BorelSpace E] {σ : Measure E}
    [IsFiniteMeasureOnCompacts σ] {w : E → ℝ}

theorem geo_period_ball {A : Type*} [AddCommGroup A] (q : E →+ A)
    [DiscreteTopology q.ker] [Countable q.ker] [VAddInvariantMeasure q.ker E σ]
    {D : Set E} (hD : IsAddFundamentalDomain q.ker D σ)
    (hb : Bornology.IsBounded D) {z : E} {r : ℝ} (hi : InjOn q (ball z r))
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hper : ∀ g ∈ q.ker, ∀ x, w (g+x) = w x) :
    ∫ x in ball z r, w x ∂σ ≤ ∫ x in D, w x ∂σ := by
  have _ := FiniteDimensional.proper_real E
  let f := (ball z r).indicator w
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall z r) (fun x hx => ball_subset_closedBall (by
      by_contra h; exact hx (indicator_of_notMem h w)))
  have hfi : Integrable f σ := (integrable_indicator_iff measurableSet_ball).mpr
    ((hw.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall)
  have hwi : IntegrableOn w D σ :=
    (hw.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  obtain ⟨t,ht⟩ := geo_period_finite q.ker hb hc
  have hz (g : q.ker) (hg : g ∉ t) : ∫ x in D, f (g +ᵥ x) ∂σ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact (notMem_tsupport_iff_eventuallyEq.mp (ht x hx g hg)).self_of_nhds
  have hf (g : q.ker) (_ : g ∈ t) : IntegrableOn (fun x => f (g +ᵥ x)) D σ :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hfi).integrableOn
  rw [← integral_indicator measurableSet_ball,hD.integral_eq_tsum'' _ hfi,tsum_eq_sum hz,
    ← integral_finsetSum _ hf]
  refine integral_mono (integrable_finsetSum _ hf) hwi ?_
  intro x
  dsimp only
  by_cases h : ∃ g ∈ t, g.val + x ∈ ball z r
  · obtain ⟨g,hg,he⟩ := h
    have hz' (u : q.ker) (_ : u ∈ t) (hne : u ≠ g) : f (u +ᵥ x) = 0 := by
      apply indicator_of_notMem
      intro hu
      apply hne
      apply Subtype.ext
      apply add_right_cancel (b := x)
      exact hi hu he (by change q (u.val+x) = q (g.val+x)
                         rw [map_add,map_add,AddMonoidHom.mem_ker.mp u.prop,
                           AddMonoidHom.mem_ker.mp g.prop])
    rw [Finset.sum_eq_single_of_mem g hg hz']
    exact le_of_eq ((indicator_of_mem he w).trans (hper _ g.prop x))
  · push Not at h
    rw [Finset.sum_eq_zero (f := fun g => f (g +ᵥ x)) (fun g hg => indicator_of_notMem (h g hg) w)]
    exact hp x

theorem geo_weighted_upper (d : ℕ) (z : E) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : 1 ≤ s*r^2) :
    (∫ x, w x * radial d z (1/2) s x ∂σ) ≤ s^d * ∫ x in ball z r, w x ∂σ := by
  have _ := FiniteDimensional.proper_real E
  have hwi : IntegrableOn w (ball z r) σ :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hc : (1:ℝ)/2 < 1 := by norm_num
  rw [← integral_indicator measurableSet_ball,← integral_const_mul]
  refine integral_mono (geo_weighted_radial_deriv z hc hs hw hp d).2.1
    (((integrable_indicator_iff measurableSet_ball).mpr hwi).const_mul _) ?_
  intro y
  dsimp only
  by_cases hy : y ∈ ball z r
  · rw [indicator_of_mem hy,radial,mul_comm _ (w y)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.smoothTransition.le_one _)) (hp y)
  · have hn : r ≤ ‖y-z‖ := by rwa [mem_ball,dist_eq_norm,not_lt] at hy
    rw [indicator_of_notMem hy,radial,cutoff_zero hc
      (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hn _) hs.le))]
    simp

end
end Bogomolov