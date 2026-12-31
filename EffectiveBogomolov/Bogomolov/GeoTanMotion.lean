import Bogomolov.GeoTanLocalGroup

/-! Invariant differential equations. The derivative of the difference
of two solutions vanishes because the simultaneous translation by a
common curve cancels exactly in the group. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section
variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C : GeoAddChart A E)

omit [CompleteSpace E] in
theorem GeoAddChart.patch_sum :
    ∀ᶠ z in 𝓝 ((0:E),(0:E)), C.p (C.sumLaw z) = C.p z.1 + C.p z.2 := by
  have h : ContinuousAt (fun z : E × E => C.p z.1 + C.p z.2) ((0:E),(0:E)) :=
    (C.cp.comp (f := Prod.fst) continuousAt_fst).add
      (C.cp.comp (f := Prod.snd) continuousAt_snd)
  have ht := h.tendsto
  rw [C.p0,add_zero] at ht
  exact ht.eventually C.left

omit [CompleteSpace E] in
theorem GeoAddChart.patch_sub :
    ∀ᶠ z in 𝓝 ((0:E),(0:E)), C.p (C.subLaw z) = C.p z.1 - C.p z.2 := by
  have h : ContinuousAt (fun z : E × E => C.p z.1 - C.p z.2) ((0:E),(0:E)) :=
    (C.cp.comp (f := Prod.fst) continuousAt_fst).sub
      (C.cp.comp (f := Prod.snd) continuousAt_snd)
  have ht := h.tendsto
  rw [C.p0,sub_zero] at ht
  exact ht.eventually C.left

def GeoAddChart.shift (v a : E) (t : ℝ) := C.sumLaw (a,t • v)

theorem GeoAddChart.shift_motion (v : E) :
    ∀ᶠ a in 𝓝 (0:E), C.shift v a 0 = a ∧
      HasDerivAt (C.shift v a) (C.field v a) 0 ∧
      ∀ᶠ t in 𝓝 0, C.p (C.shift v a t) = C.p a + C.p (t • v) := by
  have h : Tendsto (fun a : E => (a,(0:E))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hi := C.patch_sum
  rw [nhds_prod_eq] at hi
  filter_upwards [h.eventually C.plus_analytic.eventually_analyticAt,C.right,hi.curry]
    with a ha he hp
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have h0 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.continuousAt.tendsto
  refine ⟨?_,?_,h0.eventually hp⟩
  · simp only [GeoAddChart.shift,GeoAddChart.sumLaw,zero_smul,C.p0,add_zero,he]
  · exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0:ℝ) a).prodMk ht) (by rw [zero_smul])

theorem GeoAddChart.difference_velocity (v : E) :
    ∀ᶠ z in 𝓝 ((0:E),(0:E)), DifferentiableAt ℝ C.subLaw z ∧
      fderiv ℝ C.subLaw z (C.field v z.1,C.field v z.2) = 0 := by
  have hs := C.shift_motion v
  filter_upwards [hs.prod_nhds hs,C.minus_analytic.eventually_analyticAt]
    with z hz h
  obtain ⟨⟨ha,hda,hpa⟩,⟨hb,hdb,hpb⟩⟩ := hz
  refine ⟨h.differentiableAt,?_⟩
  have hc := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (hda.prodMk hdb) (by rw [ha,hb])
  have he : (C.subLaw ∘ (fun t => (C.shift v z.1 t,C.shift v z.2 t))) =ᶠ[𝓝 0]
      (fun _ => C.subLaw z) := by
    filter_upwards [hpa,hpb] with t ht ht'
    simp only [Function.comp_apply,GeoAddChart.subLaw,ht,ht',add_sub_add_right_eq_sub]
  exact (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

omit [IsTopologicalAddGroup A] in
theorem GeoAddChart.field_curve (v : E) :
    ∃ α : ℝ → E, α 0 = 0 ∧ HasStrictDerivAt α v 0 ∧
      ∀ᶠ t in 𝓝 0, HasDerivAt α (C.field v (α t)) t := by
  obtain ⟨α,hα,ε,hε,hd⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (C.field_smooth v) 0
  have he : ∀ᶠ t in 𝓝 0, HasDerivAt α (C.field v (α t)) t :=
    Filter.eventually_of_mem (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)) hd
  have h := (C.field_smooth v).continuousAt
  have hc : ContinuousAt (C.field v ∘ α) 0 :=
    (show ContinuousAt (C.field v) (α 0) by rw [hα]; exact h).comp
      he.self_of_nhds.continuousAt
  have hst := hasStrictDerivAt_of_hasDerivAt_of_continuousAt he hc
  exact ⟨α,hα,by rw [hα,C.zero_direction_right] at hst; exact hst,he⟩

end
end Bogomolov
