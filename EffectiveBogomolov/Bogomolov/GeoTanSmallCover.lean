import Bogomolov.GeoTanArea

/-! Finite covers of a compact Hausdorff-null set by open balls,
with arbitrarily small sum of powers of their radii. -/
namespace Bogomolov
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [MetricSpace E] [Nonempty E] {n : ℕ}

theorem geo_enlarge_to_ball (hn : 0 < n) (s : Set E) (hs : ediam s < 1)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (x : E) (r : ℝ), 0 < r ∧ r < 1 ∧ s ⊆ ball x r ∧
      ENNReal.ofReal (r^n) ≤ (⨆ _ : s.Nonempty, ediam s ^ (n:ℝ)) + δ := by
  have ht : ediam s ≠ ⊤ := (hs.trans ENNReal.one_lt_top).ne
  have hd : diam s < 1 := by
    have h := (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hs
    rw [ENNReal.toReal_one] at h
    exact h
  have he : ENNReal.ofReal ((diam s)^n) = ⨆ _ : s.Nonempty, ediam s ^ (n:ℝ) := by
    rcases s.eq_empty_or_nonempty with rfl|he
    · simp [zero_pow hn.ne']
    · have _ : Nonempty s.Nonempty := ⟨he⟩
      rw [ENNReal.ofReal_pow diam_nonneg,show diam s = (ediam s).toReal from rfl,
        ENNReal.ofReal_toReal ht,ciSup_const (ι := s.Nonempty),ENNReal.rpow_natCast]
  let u := ENNReal.ofReal ((diam s)^n) + δ
  have hc : Continuous (fun r : ℝ => ENNReal.ofReal (r^n)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.pow _)
  have hmem : ∀ᶠ r in 𝓝[>] (diam s), ENNReal.ofReal (r^n) < u :=
    hc.continuousWithinAt.tendsto.eventually
      (Iio_mem_nhds (ENNReal.lt_add_right ENNReal.ofReal_ne_top hδ.ne'))
  have hlt : ∀ᶠ r in 𝓝[>] (diam s), r < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  obtain ⟨r,hr,hr',hr''⟩ := ((eventually_mem_nhdsWithin
    (s := Ioi (diam s)) (a := diam s)).and (hlt.and hmem)).exists
  have hx : ∃ x : E, s ⊆ ball x r := by
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨Classical.arbitrary E,h ▸ empty_subset _⟩
    · exact ⟨x,fun _ hy => (dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr ht) hy hx).trans_lt hr⟩
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,r,lt_of_le_of_lt diam_nonneg hr,hr',hx,by rw [← he]; exact hr''.le⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem geo_small_cover {S : Set E} (hS : IsCompact S)
    (hn : 0 < n) (hz : Measure.hausdorffMeasure (n:ℝ) S = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (x : ℕ → E) (r : ℕ → ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧ S ⊆ ⋃ i ∈ s, ball (x i) (r i) ∧
        ∑ i ∈ s, (r i)^n < ε := by
  have hp := ENNReal.half_pos (ENNReal.ofReal_pos.mpr hε).ne'
  rw [Measure.hausdorffMeasure_apply] at hz
  have h := (iSup_le_iff.mp (iSup_le_iff.mp hz.le (1/2))
    (ENNReal.half_pos one_ne_zero)).trans_lt hp
  simp only [iInf_lt_iff] at h
  obtain ⟨t,ht,hb,hm⟩ := h
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable' hp.ne' ℕ
  choose x r hr hr' he hl using fun i => geo_enlarge_to_ball hn (t i)
    ((hb i).trans_lt (by norm_num : (1:ℝ≥0∞)/2 < 1)) (hδ i)
  have hc : S ⊆ ⋃ i, ball (x i) (r i) := ht.trans (iUnion_mono he)
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  refine ⟨s,x,r,hr,hr',hs,?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hr i).le _)]
  refine (sum_le_tsum _).trans_lt ((tsum_le_tsum hl).trans_lt ?_)
  rw [tsum_add]
  exact (ENNReal.add_lt_add hm hδ').trans_eq (ENNReal.add_halves _)

end
end Bogomolov