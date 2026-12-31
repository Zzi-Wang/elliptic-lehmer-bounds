import Bogomolov.GeoTanLattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening

/-! A compactly supported partition of unity for the action of a
full lattice by translations. On any bounded set only finitely many
translates contribute, with the same finite set valid nearby. -/
namespace Bogomolov
open Set Filter Topology Metric Module
open scoped Pointwise
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    (Γ : AddSubgroup E) [DiscreteTopology Γ]

def geoPeriodize (f : E → V) (x : E) := ∑' g : Γ, f (g.val + x)

omit [DiscreteTopology Γ] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem geoPeriodize_periodic (f : E → V) (g : Γ) (x : E) :
    geoPeriodize Γ f (g.val + x) = geoPeriodize Γ f x := by
  unfold geoPeriodize
  rw [← (Equiv.addRight g).tsum_eq (fun h : Γ => f (h.val+x))]
  exact tsum_congr fun h => congrArg f (add_assoc h.val g.val x).symm

theorem geo_period_finite {S : Set E} (hs : Bornology.IsBounded S)
    {f : E → V} (hc : HasCompactSupport f) :
    ∃ t : Finset Γ, ∀ x ∈ S, ∀ g : Γ, g ∉ t → g.val + x ∉ tsupport f := by
  classical
  have _ := FiniteDimensional.proper_real E
  have h : ((tsupport f - S) ∩ (Γ : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (hc.isCompact.isBounded.sub hs) AddSubgroup.isClosed_of_discreteTopology
  have h' := h.preimage (Subtype.val_injective (p := fun y => y ∈ Γ)).injOn
  refine ⟨h'.toFinset,fun x hx g hg he => hg ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨Set.mem_sub.mpr ⟨_,he,x,hx,add_sub_cancel_right g.val x⟩,g.prop⟩

theorem geoPeriodize_local {S : Set E} (hs : Bornology.IsBounded S)
    {f : E → V} (hc : HasCompactSupport f) :
    ∃ t : Finset Γ, (∀ x ∈ S, ∀ g : Γ, g ∉ t → g.val+x ∉ tsupport f) ∧
      ∀ x ∈ S, geoPeriodize Γ f =ᶠ[𝓝 x] (fun y => ∑ g ∈ t, f (g.val+y)) := by
  obtain ⟨t,h⟩ := geo_period_finite Γ (hs.thickening (δ := 1)) hc
  have hs' : S ⊆ thickening 1 S := self_subset_thickening (by norm_num) _
  refine ⟨t,fun x hx => h x (hs' hx),fun x hx => ?_⟩
  filter_upwards [isOpen_thickening.mem_nhds (hs' hx)] with y hy
  exact tsum_eq_sum fun g hg => (notMem_tsupport_iff_eventuallyEq.mp (h y hy g hg)).self_of_nhds

theorem geoPeriodize_smooth [NormedSpace ℝ V] {f : E → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ContDiff ℝ 1 (geoPeriodize Γ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s,_,he⟩ := geoPeriodize_local Γ (show Bornology.IsBounded ({x} : Set E) from
    isCompact_singleton.isBounded) hc
  refine ContDiffAt.congr_of_eventuallyEq ?_ (he x (mem_singleton _))
  exact ContDiffAt.sum fun g _ => (hf.comp (contDiff_const.add contDiff_id)).contDiffAt

theorem geoPeriodize_positive {f : E → ℝ} (hc : HasCompactSupport f) (hf : ∀ x, 0 ≤ f x)
    {x : E} (g : Γ) (hg : 0 < f (g.val + x)) : 0 < geoPeriodize Γ f x := by
  obtain ⟨s,h,he⟩ := geoPeriodize_local Γ (show Bornology.IsBounded ({x} : Set E) from
    isCompact_singleton.isBounded) hc
  have hm : g ∈ s := by
    by_contra hn
    exact h x (mem_singleton _) g hn (subset_tsupport _ hg.ne')
  rw [(he x (mem_singleton _)).self_of_nhds]
  exact hg.trans_le (Finset.single_le_sum (f := fun g : Γ => f (g.val+x)) (fun _ _ => hf _) hm)

theorem geo_periodic_cut {D : Set E} (hd : Bornology.IsBounded D)
    (hΓ : ∀ x : E, ∃ g : Γ, g.val + x ∈ D) :
    ∃ b : E → ℝ, ContDiff ℝ 1 b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x) ∧ ∀ x, geoPeriodize Γ b x = 1 := by
  obtain ⟨r,hr,hsub⟩ := hd.subset_ball_lt 0 0
  let f : ContDiffBump (0:E) := ⟨r,r+1,hr,lt_add_one _⟩
  have hf : ContDiff ℝ 1 (f : E → ℝ) := f.contDiff (n := 1)
  let F := geoPeriodize Γ (f : E → ℝ)
  have hp (x) : 0 < F x := by
    obtain ⟨g,hg⟩ := hΓ x
    apply geoPeriodize_positive Γ f.hasCompactSupport (fun _ => f.nonneg) g
    rw [f.one_of_mem_closedBall (ball_subset_closedBall (hsub hg))]
    exact zero_lt_one
  refine ⟨(f : E → ℝ) / F,hf.div (geoPeriodize_smooth Γ hf f.hasCompactSupport)
      (fun x => (hp x).ne'),?_,fun x => div_nonneg f.nonneg (hp x).le,fun x => ?_⟩
  · refine f.hasCompactSupport.mono fun x hx h => hx ?_
    rw [Pi.div_apply,h,zero_div]
  · have he (g : Γ) : ((f : E → ℝ) / F) (g.val+x) = f (g.val+x) / F x := by
      rw [Pi.div_apply,show F (g.val+x) = F x from geoPeriodize_periodic Γ _ g x]
    unfold geoPeriodize
    simp only [he,tsum_div_const]
    exact div_self (hp x).ne'

end
end Bogomolov