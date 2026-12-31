import Bogomolov.GeoTanPatchStokes
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! From one regular chart to arbitrary tests supported away from
the exceptional set. Successive smooth cutoffs remove a finite cover
of the compact support. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem geo_cut_support (V : E → E) {b : E → ℝ} {U : Set E}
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

theorem geo_local_vanishing (M : (E → E) → ℝ)
    (h0 : M 0 = 0)
    (hsub : ∀ f g, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      HasCompactSupport f → HasCompactSupport g → M (f-g) = M f - M g)
    {V : E → E} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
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
  suffices ∀ t : Finset (tsupport V), ∀ f : E → E, ContDiff ℝ 1 f → HasCompactSupport f →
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
      obtain ⟨hm,hn⟩ := geo_cut_support f hβ' hy
      have he := hsup hm
      rw [Finset.set_biUnion_insert] at he
      exact he.resolve_left hn
    have hh := ih (f - β • f) (hf.sub hg) (hfc.sub hgc) hu
    rwa [hsub _ _ hf hg hfc hgc,hz,sub_zero] at hh

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geoFirstVariation_zero (S : Set A) : geoFirstVariation D e S 0 = 0 := by
  simp [geoFirstVariation,geoTangentialDiv,geoProjTrace_zero]

theorem geoFirstVariation_sub (hs : IntegralProper P S)
    {V W : E → E} (hv : ContDiff ℝ 1 V) (hw : ContDiff ℝ 1 W)
    (hvc : HasCompactSupport V) (hwc : HasCompactSupport W) :
    geoFirstVariation D e S (V-W) = geoFirstVariation D e S V - geoFirstVariation D e S W := by
  unfold geoFirstVariation
  rw [geoTangentialDiv_sub D e S hv hw]
  exact integral_sub (geoTangentialDiv_integrable D e hs hv hvc)
    (geoTangentialDiv_integrable D e hs hw hwc)

theorem geo_off_bad_stokes (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {V : E → E} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hbad : ∀ x ∈ tsupport V, geoUniform D e x ∉ geoBad P S) :
    geoFirstVariation D e S V = 0 := by
  refine geo_local_vanishing _ (geoFirstVariation_zero D e S)
    (fun _ _ => geoFirstVariation_sub D e hs) hv hc ?_
  intro x hx
  by_cases hm : geoUniform D e x ∈ S
  · exact geo_local_stokes D e he hs ⟨hm,hbad _ hx⟩
  · let U := (geoPeriodicLift D e S)ᶜ
    refine ⟨U,(geoPeriodicLift_closed D e hs.closed).isOpen_compl.mem_nhds hm,
      fun f _ hs' => ?_⟩
    apply integral_eq_zero_of_ae
    filter_upwards [geoCycle_mem D e hs.closed] with y hy
    exact geoTangentialDiv_zero D e S (fun h => hs' h hy)

end
end Bogomolov