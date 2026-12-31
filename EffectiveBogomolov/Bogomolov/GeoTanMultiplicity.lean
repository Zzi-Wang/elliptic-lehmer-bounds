import Bogomolov.GeoTanAreaFormula

/-! A finite choice of projections, with bounded generic multiplicity,
bounds the Hausdorff area of a set covered by local inverse Lipschitz
patches. The multiplicity bound need only hold almost everywhere. -/
namespace Bogomolov
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {X Y Z J : Type*}

theorem geo_fiber_mass [MeasurableSpace Y] {s : Set X} {T : ℕ → Set X}
    (ht : ∀ i, T i ⊆ s) (hd : Pairwise (Function.onFun Disjoint T))
    {g : X → Z} (hg : InjOn g s) {f : X → Y} {μ : Measure Y} {N : ℕ}
    (hN : ∀ᵐ y ∂μ, ∃ R : Finset Z, R.card ≤ N ∧ ∀ x ∈ s, f x = y → g x ∈ R)
    {B : Set Y} (hb : MeasurableSet B) (hf : MapsTo f s B) (t : Finset ℕ)
    (hm : ∀ i ∈ t, MeasurableSet (f '' T i)) :
    ∑ i ∈ t, μ (f '' T i) ≤ N * μ B := by
  classical
  let A := fun i => f '' T i
  let F := fun i => (A i).indicator (1 : Y → ℝ≥0∞)
  have he : ∑ i ∈ t, μ (f '' T i) = ∫⁻ y, ∑ i ∈ t, F i y ∂μ := by
    rw [lintegral_finsetSum t (fun i hi => measurable_one.indicator (hm i hi))]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hm i hi)).symm
  rw [he,← lintegral_indicator_one hb,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hN] with y hy
  obtain ⟨R,hr,hR⟩ := hy
  by_cases h : y ∈ B
  · let W := t.filter fun i => y ∈ A i
    have hw (i : W) : y ∈ f '' T i.val := (Finset.mem_filter.mp i.prop).2
    choose u hu he using fun i : W => hw i
    let p := fun i : W => (⟨g (u i),hR _ (ht _ (hu i)) (he i)⟩ : R)
    have hp : Function.Injective p := by
      intro i j hij
      have hx : u i = u j := hg (ht _ (hu i)) (ht _ (hu j)) (congrArg Subtype.val hij)
      by_contra hn
      have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
      exact Set.disjoint_left.mp (hd hne) (hu i) (hx.symm ▸ hu j)
    have hle := Fintype.card_le_of_injective p hp
    rw [Fintype.card_coe,Fintype.card_coe] at hle
    rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    simp only [F,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]
    exact Nat.cast_le.mpr (hle.trans hr)
  · rw [Set.indicator_of_notMem h,mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem
      (show y ∉ A i from fun ⟨x,hx,hxy⟩ => h (hxy ▸ hf (ht _ hx))) _)

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype J] [Nonempty J]

theorem geo_area_finite_projections {s : Set X} (hs : MeasurableSet s) (n : ℕ)
    {g : X → Z} (hg : InjOn g s) (F : J → X → Y) (hc : ∀ j, ContinuousOn (F j) s)
    {B : J → Set Y} (hb : ∀ j, MeasurableSet (B j)) (hf : ∀ j, MapsTo (F j) s (B j))
    {N : J → ℕ} (hN : ∀ j, ∀ᵐ y ∂geoArea Y n,
      ∃ R : Finset Z, R.card ≤ N j ∧ ∀ x ∈ s, F j x = y → g x ∈ R)
    {K : ℝ≥0} (hK : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ j,
      ∀ u ∈ s ∩ U, ∀ v ∈ s ∩ U, dist u v ≤ K * dist (F j u) (F j v)) :
    geoArea X n s ≤ (K:ℝ≥0∞)^n * ∑ j, N j * geoArea Y n (B j) := by
  classical
  let P := fun t => ∃ j, ∀ u ∈ s ∩ t, ∀ v ∈ s ∩ t, dist u v ≤ K * dist (F j u) (F j v)
  have hp : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ t ⊆ U, MeasurableSet t → P t := by
    intro x hx
    obtain ⟨U,hU,j,hj⟩ := hK x hx
    exact ⟨U,hU,fun t ht _ => ⟨j,fun u hu v hv =>
      hj _ ⟨hu.1,ht hu.2⟩ _ ⟨hv.1,ht hv.2⟩⟩⟩
  obtain ⟨T,he,hdis,hm,hT⟩ := geo_measurable_pieces hs P
    ⟨Classical.arbitrary J,by simp⟩ hp
  choose p hp using hT
  have ht (i) : T i ⊆ s := he ▸ subset_iUnion T i
  have hl (i) (u) (hu : u ∈ T i) (v) (hv : v ∈ T i) :
      dist u v ≤ K * dist (F (p i) u) (F (p i) v) :=
    hp i u ⟨ht _ hu,hu⟩ v ⟨ht _ hv,hv⟩
  have hmi (i) : MeasurableSet (F (p i) '' T i) := by
    apply (hm i).image_of_continuousOn_injOn ((hc _).mono (ht i))
    intro u hu v hv huv
    have h := hl i u hu v hv
    rw [huv,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have h₁ (i) : geoArea X n (T i) ≤ (K:ℝ≥0∞)^n * geoArea Y n (F (p i) '' T i) := by
    have h := geoArea_compare (f := id) (hl i) n
    rwa [image_id] at h
  rw [← he,measure_iUnion hdis hm]
  refine (tsum_le_tsum (show (fun i => geoArea X n (T i)) ≤
    fun i => (K:ℝ≥0∞)^n * geoArea Y n (F (p i) '' T i) from h₁)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right (tsum_le_of_sum_le' (by positivity) fun t => ?_) _
  rw [← Finset.sum_fiberwise t p]
  refine Finset.sum_le_sum fun j _ => ?_
  let t' := t.filter fun i => p i = j
  have hmeas : ∀ i ∈ t', MeasurableSet (F j '' T i) := by
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hmi i
  refine le_trans (le_of_eq ?_) (geo_fiber_mass ht hdis hg (hN j) (hb j) (hf j) t' hmeas)
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

end
end Bogomolov