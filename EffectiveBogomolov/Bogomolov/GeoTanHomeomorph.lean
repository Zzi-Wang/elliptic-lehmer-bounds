import Bogomolov.GeoTanPoint

/-! Actual local homeomorphisms in the complex topology. The source
may be the full subvariety at a regular point or a relative open
neighbourhood inside it. -/
namespace Bogomolov
open Set Filter MvPolynomial Topology
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem geo_local_homeomorph {f : X → Y} {g : Y → X} {x : X} {y : Y}
    (h : f x = y) {P : X → Prop} {Q : Y → Prop}
    (hf : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a ∧ P a)
    (hg : ∀ᶠ b in 𝓝 y, ContinuousAt g b ∧ f (g b) = b ∧ Q b) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (⇑e) = f ∧ (⇑e.symm) = g ∧
      (∀ a ∈ e.source, P a) ∧ (∀ b ∈ e.target, Q b) := by
  obtain ⟨U,hu,hU,hx⟩ := eventually_nhds_iff.mp hf
  obtain ⟨V,hv,hV,hy⟩ := eventually_nhds_iff.mp hg
  have hc : ContinuousOn f U := continuousOn_of_forall_continuousAt fun a ha => (hu a ha).1
  have hd : ContinuousOn g V := continuousOn_of_forall_continuousAt fun b hb => (hv b hb).1
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun {a} ha => ⟨ha.2,show g (f a) ∈ U by rw [(hu a ha.1).2.1]; exact ha.1⟩
    map_target' := fun {b} hb => ⟨hb.2,show f (g b) ∈ V by rw [(hv b hb.1).2.1]; exact hb.1⟩
    left_inv' := fun {a} ha => (hu a ha.1).2.1
    right_inv' := fun {b} hb => (hv b hb.1).2.1
    continuousOn_toFun := hc.mono inter_subset_left
    continuousOn_invFun := hd.mono inter_subset_left
    open_source := hc.isOpen_inter_preimage hU hV
    open_target := hd.isOpen_inter_preimage hV hU }
  exact ⟨e,⟨hx,show f x ∈ V by rw [h]; exact hy⟩,rfl,rfl,
    fun a ha => (hu a ha.1).2.2,fun b hb => (hv b hb.1).2.2⟩

variable {I A : Type*} [AddCommGroup A] {P : A → I → ℂ} {S T : Set A}
    {H : KummerPresentation P} {x : A}

theorem geoRep_continuous_near (H : KummerPresentation P) {y : A} (hy : P y (H.entry x) ≠ 0) :
    @ContinuousAt _ _ (geoTopology H) _ (geoRep H x) y := by
  let _ := geoTopology H
  have he : geoRep H x = (fun z : Projectivization ℂ (I → ℂ) =>
      geoScale (H.entry x) (P x (H.entry x)) z.rep) ∘ geoClass H :=
    funext fun a => (geoScale_rep _ _ (H.nonzero a)).symm
  rw [he]
  exact (geoScale_rep_continuousAt _ _ (H.nonzero y) hy).comp (f := geoClass H) (x := y)
    (show Continuous (geoClass H) from continuous_induced_dom).continuousAt

variable [Fintype I] [DecidableEq I] (C : GeoChart H S x)

theorem GeoChart.vector_continuous_near :
    ∀ᶠ y in @nhds _ (geoTopology H) x, @ContinuousAt _ _ (geoTopology H) _ C.vectorMap y := by
  let _ := geoTopology H
  filter_upwards [geoRep_eventually H x] with y hy
  exact (C.coord.continuous_of_finiteDimensional.continuousAt (x := geoRep H x y)).comp
    (f := geoRep H x) (x := y) (geoRep_continuous_near H hy.1)

def GeoChart.pointIn (hx : x ∈ T) (u : geoTangent H S x) : T := by
  classical
  exact if h : C.pointMap u ∈ T then ⟨C.pointMap u,h⟩ else ⟨x,hx⟩

variable (D : PolarizedModel P) (C : GeoChart D.toKummerPresentation S x)

theorem GeoChart.pointIn_eq (hs : @IsClosed _ (zariski P) S)
    (hx : x ∈ T) (ht : ∀ᶠ y in @nhds _ (geoTopology D.toKummerPresentation) x, y ∈ S → y ∈ T) :
    ∀ᶠ u in 𝓝 0, (C.pointIn hx u).val = C.pointMap u := by
  let _ := geoTopology D.toKummerPresentation
  have h := C.point_continuous.self_of_nhds.tendsto
  rw [C.point_center D] at h
  filter_upwards [C.point_mem hs,h.eventually ht] with u hu hy
  simp only [GeoChart.pointIn,dite_eq_left (hy hu)]

theorem GeoChart.homeomorph (hs : @IsClosed _ (zariski P) S)
    (hx : x ∈ T) (ht : T ⊆ S)
    (ho : ∀ᶠ y in @nhds _ (geoTopology D.toKummerPresentation) x, y ∈ S → y ∈ T) :
    let _ := geoTopology D.toKummerPresentation
    ∃ e : OpenPartialHomeomorph T (geoTangent D.toKummerPresentation S x),
      (⟨x,hx⟩ : T) ∈ e.source ∧ (⇑e) = C.vectorMap ∘ Subtype.val ∧
      (⇑e.symm) = C.pointIn hx ∧
      (∀ a ∈ e.source, P a (D.entry x) ≠ 0) ∧
      (∀ b ∈ e.target, AnalyticAt ℂ C.param b ∧
        geoRep D.toKummerPresentation x (e.symm b).val = C.param b) := by
  let _ := geoTopology D.toKummerPresentation
  let y : T := ⟨x,hx⟩
  have he := C.pointIn_eq D hs hx ho
  have hf : ∀ᶠ a in 𝓝 y, ContinuousAt (C.vectorMap ∘ Subtype.val) a ∧
      C.pointIn hx (C.vectorMap a) = a ∧ P a (D.entry x) ≠ 0 := by
    have hval : Tendsto (Subtype.val : T → A) (𝓝 y) (𝓝 x) := continuous_subtypeVal.continuousAt
    have hvec : Tendsto C.vectorMap (𝓝 x) (𝓝 0) :=
      C.vector_center ▸ C.vector_continuous.tendsto
    filter_upwards [hval.eventually C.vector_continuous_near,(hvec.comp hval).eventually he,
      hval.eventually (C.point_vector D),hval.eventually (geoRep_eventually _ x)]
      with a ha he' hp hn
    exact ⟨ha.comp continuous_subtypeVal.continuousAt,Subtype.ext (he'.trans (hp (ht a.prop))),hn.1⟩
  have hg : ∀ᶠ b in 𝓝 0, ContinuousAt (C.pointIn hx) b ∧
      (C.vectorMap ∘ Subtype.val) (C.pointIn hx b) = b ∧
      (AnalyticAt ℂ C.param b ∧
        geoRep D.toKummerPresentation x (C.pointIn hx b).val = C.param b) := by
    filter_upwards [he,he.eventually_nhds,C.point_continuous,C.vector_point,
      C.param_analytic.eventually_analyticAt,C.point_normalized] with b hb he' hc hv ha hn
    refine ⟨?_,?_,ha,?_⟩
    · exact tendsto_subtype_rng.mpr
        ((show ContinuousAt (fun u => (C.pointIn hx u).val) b from hc.congr_of_eventuallyEq he').tendsto)
    · rw [Function.comp_apply,hb,hv]
    · rw [hb,hn]
  obtain ⟨e,hy,he₁,he₂,hn,ha⟩ :=
    geo_local_homeomorph (x := y) (y := 0) (f := C.vectorMap ∘ Subtype.val)
      (g := C.pointIn hx) C.vector_center hf hg
  exact ⟨e,hy,he₁,he₂,hn,by rw [he₂]; exact ha⟩

theorem GeoChart.ambient_homeomorph
    (C : GeoChart D.toKummerPresentation univ x) :
    let _ := geoTopology D.toKummerPresentation
    ∃ e : OpenPartialHomeomorph A (geoTangent D.toKummerPresentation univ x),
      x ∈ e.source ∧ (⇑e) = C.vectorMap ∧ (⇑e.symm) = C.pointMap ∧
      (∀ a ∈ e.source, P a (D.entry x) ≠ 0) ∧ (∀ b ∈ e.target,
        AnalyticAt ℂ C.param b ∧ geoRep D.toKummerPresentation x (C.pointMap b) = C.param b) := by
  let _ := geoTopology D.toKummerPresentation
  apply geo_local_homeomorph C.vector_center
  · filter_upwards [C.vector_continuous_near,C.point_vector D,geoRep_eventually _ x] with a ha he hn
    exact ⟨ha,he (mem_univ a),hn.1⟩
  · filter_upwards [C.point_continuous,C.vector_point,C.param_analytic.eventually_analyticAt,
      C.point_normalized] with b hb hv ha hn
    exact ⟨hb,hv,ha,hn⟩

end
end Bogomolov
