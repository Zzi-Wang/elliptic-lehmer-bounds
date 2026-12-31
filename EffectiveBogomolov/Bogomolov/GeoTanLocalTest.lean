import Bogomolov.GeoTanCutoff

/-! Localization and cutoff estimates with an arbitrary real target
space. In particular this allows scalar primitives in the theory of
oriented integration. -/
namespace Bogomolov
open Set Module Filter Topology Metric
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [InnerProductSpace ℝ E] in
theorem geo_test_cut_support (V : E → W) {b : E → ℝ} {U : Set E}
    (hb : ∀ x ∈ U, b =ᶠ[𝓝 x] 1) :
    tsupport (V - b • V) ⊆ tsupport V \ U := by
  intro x hx
  constructor
  · by_contra h
    refine (show x ∉ tsupport (V - b • V) from ?_) hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    change V y = 0 at hy
    change V y - b y • V y = 0
    rw [hy,smul_zero,sub_zero]
  · intro h
    refine (show x ∉ tsupport (V - b • V) from ?_) hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hb _ h] with y hy
    change V y - b y • V y = 0
    rw [hy,Pi.one_apply,one_smul,sub_self]

theorem geo_test_local_vanishing (M : (E → W) → ℝ)
    (h0 : M 0 = 0)
    (hsub : ∀ f g, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      HasCompactSupport f → HasCompactSupport g → M (f-g) = M f - M g)
    {V : E → W} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (h : ∀ x ∈ tsupport V, ∃ U ∈ 𝓝 x, ∀ f, ContDiff ℝ 1 f → tsupport f ⊆ U → M f = 0) :
    M V = 0 := by
  classical
  have hb (x : tsupport V) : ∃ b : ContDiffBump x.val,
      ∀ f, ContDiff ℝ 1 f → tsupport f ⊆ tsupport (b : E → ℝ) → M f = 0 := by
    obtain ⟨U,hU,hf⟩ := h _ x.prop
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
    let b : ContDiffBump x.val :=
      ⟨ε/2/2,ε/2,half_pos (half_pos hε),half_lt_self (half_pos hε)⟩
    refine ⟨b,fun f h₁ h₂ => hf f h₁ (h₂.trans ?_)⟩
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hε)).trans he
  choose b hb using hb
  let U := fun x : tsupport V => ball x.val (b x).rIn
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (b _).rIn_pos⟩)
  suffices ∀ t : Finset (tsupport V), ∀ f : E → W, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ ⋃ x ∈ t, U x → M f = 0 from this s V hv hc hs
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro f _ _ hf
    have he : f = 0 := by
      funext x
      by_contra hx
      have h := hf (subset_tsupport f hx)
      simp at h
    rw [he,h0]
  | @insert x t _ ih =>
    intro f hf hfc hsup
    let β := (b x : E → ℝ)
    have hβ : ContDiff ℝ 1 β := (b x).contDiff (n := 1)
    have hβ' (a) (ha : a ∈ U x) : β =ᶠ[𝓝 a] 1 := by
      filter_upwards [isOpen_ball.mem_nhds ha] with y hy
      exact (b x).one_of_mem_closedBall (ball_subset_closedBall hy)
    have hg := hβ.smul hf
    have hgc : HasCompactSupport (β • f) := hfc.smul_left
    have hz := hb x (β • f) hg (tsupport_smul_subset_left β f)
    have hu : tsupport (f - β • f) ⊆ ⋃ y ∈ t, U y := by
      intro y hy
      obtain ⟨hm,hn⟩ := geo_test_cut_support f hβ' hy
      have he := hsup hm
      rw [Finset.set_biUnion_insert] at he
      exact he.resolve_left hn
    have hh := ih (f - β • f) (hf.sub hg) (hfc.sub hgc) hu
    rwa [hsub _ _ hf hg hfc hgc,hz,sub_zero] at hh

theorem geo_test_cut_derivative {f : E → ℝ} {V : E → W} {x : E}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ V x) {C : ℝ}
    (h₁ : ‖V x‖ ≤ C) (h₂ : ‖fderiv ℝ V x‖ ≤ C) :
    ‖fderiv ℝ (V-f • V) x‖ ≤ geoCutError f x * C := by
  have he : V-f • V = (fun y => 1 - f y) • V := by
    funext y
    change V y - f y • V y = (1-f y) • V y
    rw [sub_smul,one_smul]
  rw [he,fderiv_smul (show DifferentiableAt ℝ (fun y => 1-f y) x from
    (differentiableAt_const _).sub hf) hv,fderiv_const_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,norm_neg,geoCutError,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))



end
end Bogomolov