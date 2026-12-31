import Bogomolov.GeoTanStrata

/-! Hausdorff codimension of singular strata and almost-everywhere
regularity for the actual periodic measure. -/
namespace Bogomolov
open Set Filter Topology Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section

theorem geoAreaFactor_ne (n : ℕ) : geoAreaFactor n ≠ 0 := by
  intro h
  have hz := geoArea_reference n
  rw [geoArea,h,zero_smul] at hz
  have hp := isOpen_univ.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) univ_nonempty
  rw [← hz] at hp
  exact lt_irrefl _ hp

theorem geo_hausdorff_above {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {n : ℕ} (h : geoArea E n s < ⊤) {m : ℝ} (hm : n < m) :
    hausdorffMeasure m s = 0 := by
  refine (hausdorffMeasure_zero_or_top hm s).resolve_right fun hn => h.ne ?_
  rw [geoArea_apply,hn]
  exact ENNReal.mul_eq_top.mpr (Or.inl ⟨ENNReal.coe_ne_zero.mpr (geoAreaFactor_ne _),rfl⟩)

theorem geo_local_null {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (μ : Measure E) {S : Set E}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, μ (U ∩ S) = 0) : μ S = 0 := by
  classical
  choose! U hu hm using h
  obtain ⟨t,ht,ht',hc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := U) (fun x hx => mem_nhdsWithin_of_mem_nhds (hu x hx))
  have _ := ht'.to_subtype
  have he : S ⊆ ⋃ x : t, U x ∩ S := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hy',hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y,hy'⟩,hxy,hx⟩
  exact measure_mono_null he (measure_iUnion_null fun x => hm _ (ht x.prop))

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geo_regular_null (hs : IntegralProper P S) {n : ℝ}
    (hn : ((2 * dimension P S : ℕ) : ℝ) < n) :
    hausdorffMeasure n (geoPeriodicLift D e (geoRegularOpen P S)) = 0 := by
  apply geo_local_null
  intro a ha
  obtain ⟨r,hr,_,hfin⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (geoCycle_local_bounds D e hs (geoRegularOpen_subset P S ha))).exists
  rw [geoCycleMeasure,Measure.restrict_apply measurableSet_ball] at hfin
  refine ⟨ball a r,ball_mem_nhds a hr,measure_mono_null ?_ (geo_hausdorff_above hfin hn)⟩
  exact inter_subset_inter_right _ (preimage_mono (show geoRegularOpen P S ⊆ S from sdiff_subset))

theorem geo_hausdorff_dimension (hS : @IsClosed _ (zariski P) S)
    (hs : S ≠ univ) {n : ℝ} (hn : ((2 * dimension P S : ℕ) : ℝ) < n) :
    hausdorffMeasure n (geoPeriodicLift D e S) = 0 := by
  let _ := zariski P
  let Q := fun T : Set A => T ≠ univ → (∀ _ : T.Nonempty, ((2 * dimension P T : ℕ) : ℝ) < n) →
    hausdorffMeasure n (geoPeriodicLift D e T) = 0
  have hm {U V : Set A} (h : U ⊆ V) (hv : V ≠ univ)
      (hk : ∀ _ : V.Nonempty, ((2 * dimension P V : ℕ) : ℝ) < n) (hu : Q U) :
      hausdorffMeasure n (geoPeriodicLift D e U) = 0 := by
    apply hu
    · exact fun he => hv (eq_univ_of_univ_subset (he ▸ h))
    · intro hne
      have hle := Nat.mul_le_mul_left 2 (dimension_mono P D.nonzero hne h)
      exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hk (hne.mono h))
  refine geo_closed_induction P Q ?_ ?_ ?_ hS hs (fun _ => hn)
  · simp [Q,geoPeriodicLift]
  · intro U V _ _ hu hv h hk
    have h₁ := hm (subset_union_left (s := U) (t := V)) h hk hu
    have h₂ := hm (subset_union_right (s := U) (t := V)) h hk hv
    exact measure_union_null h₁ h₂
  · intro T ht hi ih h hk
    have hq := geoBad_strict D.closed D.nonzero ht hi
    have h₁ := geo_regular_null D e ⟨ht,hi,h⟩ (hk hi.1)
    have h₂ := hm hq.1 h hk (ih _ hq (geoBad_closed _ _))
    conv_lhs => rw [← geoBad_union ht]
    exact measure_union_null h₁ h₂

theorem geo_proper_subset_null (hs : IntegralProper P S) {T : Set A}
    (ht : @IsClosed _ (zariski P) T) (h : T ⊂ S)
    {n : ℝ} (hn : ((2 * dimension P S : ℕ) : ℝ) - 2 < n) :
    hausdorffMeasure n (geoPeriodicLift D e T) = 0 := by
  rcases T.eq_empty_or_nonempty with rfl|hT
  · simp [geoPeriodicLift]
  have hne : T ≠ univ := fun he => hs.proper (eq_univ_of_univ_subset (he ▸ h.1))
  have hlt := dimension_strict P D.nonzero hT ht hs.integral h
  refine geo_hausdorff_dimension D e ht hne (lt_of_le_of_lt ?_ hn)
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 2 * dimension P T + 2 ≤ 2 * dimension P S by omega)

theorem geoCycle_regular_ae (hs : IntegralProper P S) :
    ∀ᵐ y ∂geoCycleMeasure D e S, geoUniform D e y ∈ geoRegularOpen P S := by
  let B := geoBad P S
  have hb : hausdorffMeasure ((2 * dimension P S : ℕ) : ℝ) (geoPeriodicLift D e B) = 0 :=
    geo_proper_subset_null D e hs (geoBad_closed _ _)
      (geoBad_strict D.closed D.nonzero hs.closed hs.integral) (by linarith)
  have hn : ∀ᵐ y ∂geoCycleMeasure D e S, geoUniform D e y ∉ B := by
    rw [ae_iff]
    simp only [not_not]
    change (geoArea E (2 * dimension P S)).restrict _ (geoPeriodicLift D e B) = 0
    rw [Measure.restrict_apply (geoPeriodicLift_closed D e (geoBad_closed P S)).measurableSet]
    exact measure_mono_null inter_subset_left (by rw [geoArea_apply,hb,mul_zero])
  filter_upwards [geoCycle_mem D e hs.closed,hn] with y hs' hn'
  exact ⟨hs',hn'⟩

end
end Bogomolov