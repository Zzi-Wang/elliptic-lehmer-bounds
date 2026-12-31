import Bogomolov.GeoTanRepresentative

/-! Recovering a group point from its homogeneous representative
and lifting the local affine parametrization to the actual variety. -/
namespace Bogomolov
open Set Filter MvPolynomial Topology
noncomputable section
variable {I A Y : Type*} [AddCommGroup A] {P : A → I → ℂ}
    {S : Set A} {x : A} (H : KummerPresentation P)

def geoPull (P : A → I → ℂ) (z : I → ℂ) : A := by
  classical
  exact if h : ∃ x : A, ∃ c : ℂ, c ≠ 0 ∧ z = c • P x then h.choose else 0

include H in
theorem geoPull_rep {z : I → ℂ} (hz : z ≠ 0)
    (he : ∀ f ∈ locusIdeal P univ, eval z f = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • P (geoPull P z) := by
  have h := H.closed z hz (fun f hf => he f
    (Ideal.subset_span ⟨hf.1,fun y => hf.2 y.val⟩))
  rw [geoPull,dite_eq_left h]
  exact h.choose_spec

theorem geoPull_eq (D : PolarizedModel P) {a : ℂ} (ha : a ≠ 0)
    {z : I → ℂ} (hz : z = a • P x) : geoPull P z = x := by
  have h : ∃ y : A, ∃ c : ℂ, c ≠ 0 ∧ z = c • P y := ⟨x,a,ha,hz⟩
  obtain ⟨c,hc,he⟩ := h.choose_spec
  rw [geoPull,dite_eq_left h]
  apply D.separates _ _ (c⁻¹ * a) (mul_ne_zero (inv_ne_zero hc) ha)
  rw [mul_smul,hz.symm.trans he,inv_smul_smul₀ hc]

include H in
theorem geoPull_mem (hs : @IsClosed _ (zariski P) S) {z : I → ℂ} (hz : z ≠ 0)
    (he : ∀ f ∈ locusIdeal P S, eval z f = 0) : geoPull P z ∈ S := by
  obtain ⟨c,hc,h⟩ := geoPull_rep H hz (fun _ hf =>
    he _ (locus_antitone P (subset_univ S) hf))
  by_contra hn
  obtain ⟨d,f,hf,hm,hne⟩ := separate_form P hs hn
  have he' := he f hm
  rw [h,hf.eval_smul] at he'
  exact mul_ne_zero (pow_ne_zero _ hc) hne he'

theorem geo_tendsto_scaled {l : Filter Y} {f : Y → A} {p : Y → I → ℂ} {v : I → ℂ}
    (hp : Tendsto p l (𝓝 v))
    (he : ∀ᶠ y in l, ∃ c : ℂ, c ≠ 0 ∧ p y = c • P (f y))
    {a : ℂ} (ha : a ≠ 0) (hv : v = a • P x) :
    Tendsto f l (@nhds _ (geoTopology H) x) := by
  have h := hp.const_smul a⁻¹
  rw [hv,inv_smul_smul₀ ha] at h
  apply geo_tendsto H h
  filter_upwards [he] with y hy
  obtain ⟨c,hc,he'⟩ := hy
  exact ⟨a⁻¹ * c,mul_ne_zero (inv_ne_zero ha) hc,by rw [he',mul_smul]⟩

variable [Fintype I] [DecidableEq I] {H : KummerPresentation P}
    (C : GeoChart H S x)

def GeoChart.pointMap (u : geoTangent H S x) := geoPull P (C.param u)

def GeoChart.vectorMap (y : A) := C.coord (geoRep H x y)

theorem GeoChart.vector_center : C.vectorMap x = 0 := by
  rw [GeoChart.vectorMap,geoRep_self,C.coord_center]

theorem GeoChart.vector_continuous :
    @ContinuousAt _ _ (geoTopology H) _ C.vectorMap x := by
  let _ := geoTopology H
  exact (C.coord.continuous_of_finiteDimensional.continuousAt (x := geoRep H x x)).comp
    (f := geoRep H x) (x := x) (geoRep_continuousAt H x)

theorem GeoChart.point_nonzero : ∀ᶠ u in 𝓝 0, C.param u ≠ 0 :=
  C.param_analytic.continuousAt.eventually_ne (by rw [C.param_zero]; exact H.nonzero _)

theorem GeoChart.point_mem (hs : @IsClosed _ (zariski P) S) :
    ∀ᶠ u in 𝓝 0, C.pointMap u ∈ S := by
  filter_upwards [C.point_nonzero,C.param_equations] with u hn he
  exact geoPull_mem H hs hn he

theorem GeoChart.point_rep :
    ∀ᶠ u in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ C.param u = c • P (C.pointMap u) := by
  filter_upwards [C.point_nonzero,C.param_equations] with u hn he
  exact geoPull_rep H hn (fun _ hf => he _ (locus_antitone P (subset_univ S) hf))

theorem GeoChart.point_normalized :
    ∀ᶠ u in 𝓝 0, geoRep H x (C.pointMap u) = C.param u := by
  filter_upwards [C.point_rep,C.param_pivot] with u hu hp
  obtain ⟨a,ha,he⟩ := hu
  rw [GeoChart.pointMap] at he ⊢
  unfold geoRep
  rw [← geoScale_smul _ _ _ ha,← he,← hp,geoScale_self]
  rw [hp]
  exact H.entry_ne x

theorem GeoChart.vector_point : ∀ᶠ u in 𝓝 0, C.vectorMap (C.pointMap u) = u := by
  filter_upwards [C.point_normalized,C.coord_param] with u h hv
  rw [GeoChart.vectorMap,h,hv]

theorem GeoChart.point_continuous :
    ∀ᶠ u in 𝓝 0, @ContinuousAt _ _ _ (geoTopology H) C.pointMap u := by
  filter_upwards [C.point_rep,C.point_rep.eventually_nhds,
    C.param_analytic.eventually_analyticAt] with u hu he ha
  obtain ⟨c,hc,hval⟩ := hu
  exact geo_tendsto_scaled H ha.continuousAt he hc hval

variable (D : PolarizedModel P) (C : GeoChart D.toKummerPresentation S x)

theorem GeoChart.point_center : C.pointMap 0 = x := by
  rw [GeoChart.pointMap,C.param_zero]
  exact geoPull_eq D one_ne_zero (by rw [one_smul])

theorem GeoChart.point_vector :
    ∀ᶠ y in @nhds _ (geoTopology D.toKummerPresentation) x,
      y ∈ S → C.pointMap (C.vectorMap y) = y := by
  let _ := geoTopology D.toKummerPresentation
  have ht := (geoRep_continuousAt D.toKummerPresentation x).tendsto
  rw [geoRep_self] at ht
  filter_upwards [ht.eventually C.param_coord,geoRep_eventually D.toKummerPresentation x]
    with y he hy
  intro hym
  obtain ⟨_,hi,c,hc,hc'⟩ := hy
  have heq : ∀ f ∈ locusIdeal P S, eval (geoRep D.toKummerPresentation x y) f = 0 := by
    rw [hc']
    exact geo_scaled_point hym _
  rw [GeoChart.pointMap,GeoChart.vectorMap,he heq hi]
  exact geoPull_eq D hc hc'

end
end Bogomolov
