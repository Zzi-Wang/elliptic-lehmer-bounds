import Bogomolov.GeoTanAreaDist

/-! The area formula for an injectively parametrized immersed patch.
The domain is only required to be Borel. The differentiability and
injectivity of the derivative are pointwise conditions on that domain. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped ENNReal NNReal
noncomputable section

theorem geo_measurable_pieces {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    (P : Set X → Prop) (h0 : P ∅)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ t ⊆ U, MeasurableSet t → P t) :
    ∃ T : ℕ → Set X, (⋃ n, T n) = s ∧ Pairwise (Function.onFun Disjoint T) ∧
      (∀ n, MeasurableSet (T n)) ∧ ∀ n, P (T n) := by
  classical
  rcases s.eq_empty_or_nonempty with h'|h'
  · subst s
    exact ⟨fun _ => ∅,by simp,fun _ _ _ => disjoint_empty _,fun _ => MeasurableSet.empty,
      fun _ => h0⟩
  choose! U hu hp using h
  let V := fun x => interior (U x)
  have hv (x) (hx : x ∈ s) : V x ∈ 𝓝[s] x :=
    mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hu x hx))
  obtain ⟨t,ht,ht',hc⟩ := TopologicalSpace.countable_cover_nhdsWithin hv
  have htne : t.Nonempty := by
    obtain ⟨x,hx⟩ := h'
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hy',_⟩ := mem_iUnion.mp hy
    exact ⟨y,hy'⟩
  obtain ⟨a,ha⟩ := ht'.exists_eq_range htne
  let W := fun i => s ∩ V (a i)
  have hw (i) : MeasurableSet (W i) := hs.inter isOpen_interior.measurableSet
  refine ⟨disjointed W,?_,disjoint_disjointed W,MeasurableSet.disjointed hw,fun n => ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hy',hxy⟩ := mem_iUnion.mp hy
    obtain ⟨n,rfl⟩ := (show y ∈ range a from ha ▸ hy')
    exact mem_iUnion.mpr ⟨n,hx,hxy⟩
  · have hn : a n ∈ t := by rw [ha]; exact mem_range_self _
    exact hp _ (ht hn) _ ((disjointed_le W n).trans (inter_subset_right.trans interior_subset))
      (MeasurableSet.disjointed hw n)

theorem geo_ennreal_limit {a b : ℝ≥0∞} (n : ℕ)
    (h : ∀ k : ℝ≥0, 1 < k → a ≤ (k:ℝ≥0∞)^n * b) : a ≤ b := by
  have h₀ : Continuous (fun k : ℝ≥0 => ((k^n : ℝ≥0):ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp (continuous_id.pow n)
  have hc : Tendsto (fun k : ℝ≥0 => (k:ℝ≥0∞)^n)
      (𝓝[>] 1) (𝓝 (1:ℝ≥0∞)) := by
    simpa only [ENNReal.coe_pow,ENNReal.coe_one,one_pow] using
      (h₀.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto
  have ht := ENNReal.Tendsto.mul_const (b := b) hc (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun k hk => h k hk)

variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {f : W → E} {s : Set W}

theorem geo_area_formula (hn : finrank ℝ W = n) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hi : InjOn f s)
    (hd : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    geoArea E n (f '' s) = ∫⁻ x in s, ENNReal.ofReal (areaFactor f x) ∂volume := by
  let J := fun x => ENNReal.ofReal (areaFactor f x)
  have hc : ContinuousOn f s := continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  have hh (k : ℝ≥0) (hk : 1 < k) :
      geoArea E n (f '' s) ≤ (k:ℝ≥0∞)^(n+1) * (∫⁻ x in s, J x ∂volume) ∧
      (∫⁻ x in s, J x ∂volume) ≤ (k:ℝ≥0∞)^(n+1) * geoArea E n (f '' s) := by
    let P := fun t => geoArea E n (f '' t) ≤ (k:ℝ≥0∞)^(n+1) * (∫⁻ x in t, J x ∂volume) ∧
      (∫⁻ x in t, J x ∂volume) ≤ (k:ℝ≥0∞)^(n+1) * geoArea E n (f '' t)
    obtain ⟨T,he,hdis,hm,hT⟩ := geo_measurable_pieces hs P (by simp [P])
      (fun x hx => geoArea_local_compare hn (hf x hx) (hd x hx) hk)
    have ht (i) : T i ⊆ s := he ▸ subset_iUnion T i
    have hmi (i) : MeasurableSet (f '' T i) :=
      (hm i).image_of_continuousOn_injOn (hc.mono (ht i)) (hi.mono (ht i))
    have hdi : Pairwise (Function.onFun Disjoint (fun i => f '' T i)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hy'⟩
      exact Set.disjoint_left.mp (hdis hij) hx ((hi (ht j hy) (ht i hx) hy') ▸ hy)
    rw [← he,Set.image_iUnion,measure_iUnion hdi hmi,lintegral_iUnion hm hdis,
      ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact ⟨tsum_le_tsum fun i => (hT i).1, tsum_le_tsum fun i => (hT i).2⟩
  exact le_antisymm (geo_ennreal_limit _ fun k hk => (hh k hk).1)
    (geo_ennreal_limit _ fun k hk => (hh k hk).2)

end
end Bogomolov
