import Bogomolov.GeoTanMotion

/-! Integrating an invariant vector field produces a locally additive
curve. The common interval follows from a single product neighbourhood. -/
namespace Bogomolov
open Set Filter Topology Metric
noncomputable section
variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C : GeoAddChart A E)

theorem GeoAddChart.curve_difference {v : E} {α : ℝ → E} (h0 : α 0 = 0)
    (hα : ∀ᶠ t in 𝓝 0, HasDerivAt α (C.field v (α t)) t) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),
      HasDerivAt (fun t => C.subLaw (α (z.1+t),α t)) 0 z.2 ∧
      C.p (C.subLaw (α (z.1+z.2),α z.2)) = C.p (α (z.1+z.2)) - C.p (α z.2) := by
  have hsum : Tendsto (fun z : ℝ × ℝ => z.1 + z.2) (𝓝 (0,0)) (𝓝 0) := by
    have h : Continuous (fun z : ℝ × ℝ => z.1 + z.2) := continuous_fst.add continuous_snd
    simpa only [zero_add] using (h.continuousAt (x := (0,0))).tendsto
  have ht : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (0,0)) (𝓝 0) := continuous_snd.continuousAt
  have ha : Tendsto α (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hα.self_of_nhds.continuousAt.tendsto
  have hh := (ha.comp hsum).prodMk_nhds (ha.comp ht)
  filter_upwards [hsum.eventually hα,ht.eventually hα,
    hh.eventually (C.difference_velocity v),hh.eventually C.patch_sub] with z hu hv hd hp
  simp only [Function.comp_apply] at hd
  have hi := (hu.comp_const_add z.1 z.2).prodMk hv
  have h := hd.1.hasFDerivAt.comp_hasDerivAt z.2 hi
  rw [hd.2] at h
  exact ⟨h,hp⟩

theorem GeoAddChart.local_curve (v : E) :
    ∃ (γ : ℝ → A) (r : ℝ), 0 < r ∧ γ 0 = 0 ∧ ContinuousAt γ 0 ∧
      HasStrictDerivAt (C.c ∘ γ) v 0 ∧
      ∀ a b : ℝ, ‖a‖ < r → ‖b‖ < r → γ (a+b) = γ a + γ b := by
  obtain ⟨α,h0,hs,hα⟩ := C.field_curve v
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (C.curve_difference h0 hα)
  have ha : Tendsto α (𝓝 0) (𝓝 0) := by
    simpa only [h0] using hα.self_of_nhds.continuousAt.tendsto
  have hp : ContinuousAt C.p (α 0) := h0.symm ▸ C.cp
  refine ⟨C.p ∘ α,r,hr,by rw [Function.comp_apply,h0,C.p0],
    hp.comp hα.self_of_nhds.continuousAt,hs.congr_of_eventuallyEq ?_,?_⟩
  · exact (ha.eventually C.right).mono fun _ h => h.symm
  intro a b ha' hb'
  let f := fun t => C.subLaw (α (a+t),α t)
  have h (t : ℝ) (ht : t ∈ ball (0:ℝ) r) :
      HasDerivAt f 0 t ∧ C.p (f t) = C.p (α (a+t)) - C.p (α t) := by
    apply hb (y := (a,t))
    rw [Prod.dist_eq]
    exact max_lt (by simpa using ha') ht
  have hm : b ∈ ball (0:ℝ) r := by simpa using hb'
  have hm' : (0:ℝ) ∈ ball (0:ℝ) r := mem_ball_self hr
  have he : f b = f 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht => (h t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (h t ht).1.deriv) hm hm'
  have hj := congrArg C.p he
  rw [(h _ hm).2,(h _ hm').2,add_zero,h0,C.p0,sub_zero] at hj
  exact sub_eq_iff_eq_add.mp hj

end
end Bogomolov
