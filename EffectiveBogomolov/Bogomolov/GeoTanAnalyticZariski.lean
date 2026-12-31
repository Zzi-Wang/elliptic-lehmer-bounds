import Bogomolov.GeoTanHolomorphic

/-! Zariski irreducibility of images of a connected complex vector
space under maps represented locally by holomorphic homogeneous
coordinates. Only the analytic identity theorem on balls is used. -/
namespace Bogomolov
open Set Filter Module Topology Metric MvPolynomial
noncomputable section
variable {I A E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : A → I → ℂ} {f : E → A} {a : E} {n : ℕ}
    {p : MvPolynomial I ℂ}

theorem GeoHolomorphic.form_local (hf : GeoHolomorphic P f a) (hp : p.IsHomogeneous n) :
    ∃ g : E → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ x in 𝓝 a, g x = 0 ↔ eval (P (f x)) p = 0 := by
  obtain ⟨q,hq,he⟩ := hf
  refine ⟨fun x => eval (q x) p,(geo_analytic_eval _ _).comp hq,?_⟩
  filter_upwards [he] with x hx
  obtain ⟨c,hc,hc'⟩ := hx
  rw [hc',hp.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ hc)]

theorem geo_holomorphic_zariski (hf : ∀ x, GeoHolomorphic P f x) :
    @Continuous E A _ (zariski P) f := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨_,p,hp,hne,h⟩ := hU _ ha
  obtain ⟨g,hg,he⟩ := (hf a).form_local hp
  have hga : g a ≠ 0 := he.self_of_nhds.not.mpr hne
  filter_upwards [hg.continuousAt.eventually_ne hga,he] with x hx h'
  exact h _ (h'.not.mp hx)

theorem geo_holomorphic_identity (hf : ∀ x, GeoHolomorphic P f x)
    (hp : p.IsHomogeneous n) (ha : ∀ᶠ x in 𝓝 a, eval (P (f x)) p = 0) :
    ∀ x, eval (P (f x)) p = 0 := by
  let U := {x | eval (P (f x)) p = 0}
  have ho : IsClopen (interior U) := by
    refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
    intro b hb
    obtain ⟨g,hg,he⟩ := (hf b).form_local hp
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and he)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hb (ball b r) isOpen_ball (mem_ball_self hr)
    have hv : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz,mem_interior_iff_mem_nhds.mp hz'] with y hy hy'
      exact (h hy).2.mpr hy'
    have ha' : AnalyticOnNhd ℂ g (ball b r) := fun _ hy => (h hy).1
    have hz0 : AnalyticOnNhd ℂ (0 : E → ℂ) (ball b r) := fun _ _ => analyticAt_const
    have hz'' := ha'.eqOn_of_preconnected_of_eventuallyEq hz0
      (convex_ball b r).isPreconnected hz hv
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds b hr] with y hy
    exact (h hy).2.mp (hz'' hy)
  have he := ho.eq_univ ⟨a,mem_interior_iff_mem_nhds.mpr ha⟩
  exact fun x => interior_subset (show x ∈ interior U by rw [he]; trivial)

theorem geo_holomorphic_irreducible (hf : ∀ x, GeoHolomorphic P f x) :
    @IsIrreducible A (zariski P) (range f) := by
  let _ := zariski P
  refine ⟨range_nonempty _,?_⟩
  rintro U V hU hV ⟨_,⟨a,rfl⟩,ha⟩ ⟨_,⟨b,rfl⟩,hb⟩
  obtain ⟨_,p,hp,hne,h⟩ := hV _ hb
  by_contra hn
  have hz : ∀ᶠ x in 𝓝 a, eval (P (f x)) p = 0 := by
    filter_upwards [(hU.preimage (geo_holomorphic_zariski hf)).mem_nhds ha] with x hx
    exact Classical.byContradiction fun h' => hn ⟨_,mem_range_self x,hx,h _ h'⟩
  exact hne (geo_holomorphic_identity hf hp hz b)

end
end Bogomolov