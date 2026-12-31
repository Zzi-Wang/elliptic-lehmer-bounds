import Bogomolov.GeoTanLocalPush

/-! A signed area formula with an integer density for a general
analytic map. Critical points have zero weight. On the remaining
set a countable disjoint decomposition reduces to injective charts. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {s : Set W} {q : W → W}

theorem geo_signed_push_noncritical (μ : Measure W) [μ.IsAddHaarMeasure]
    (hm : MeasurableSet s) (hq : ∀ x ∈ s, AnalyticAt ℝ q x)
    (hi : IntegrableOn (geoSignedDet q) s μ)
    (hn : ∀ x ∈ s, geoSignedDet q x ≠ 0) :
    GeoSignedPush (μ.restrict s) μ (geoSignedDet q) q := by
  classical
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · subst s
    refine ⟨fun _ => 0,integrable_zero _ _ _,ae_of_all _ fun _ => ⟨0,Int.cast_zero⟩,?_,?_⟩
    · simp
    · intros; simp
  choose! U ho hu hinj hsgn using fun y (hy : y ∈ s) => geo_signed_near (hq _ hy) (hn _ hy)
  obtain ⟨t,ht,hct,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := s) (f := U)
    (fun y hy => mem_nhdsWithin_of_mem_nhds ((ho y hy).mem_nhds (hu y hy)))
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨hy',_⟩ := mem_iUnion.mp hy
  obtain ⟨p,hp⟩ := hct.exists_eq_range ⟨y,hy'⟩
  have hp' (n) : p n ∈ s := ht (hp.symm ▸ mem_range_self n)
  let V := fun n => U (p n) ∩ s
  let T := disjointed V
  have ht' (n) : MeasurableSet (T n) := MeasurableSet.disjointed (f := V)
    (fun k => (ho _ (hp' k)).measurableSet.inter hm) n
  have hs : (⋃ n, T n) = s := by
    unfold T
    rw [iUnion_disjointed]
    refine le_antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro z hz
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hcov hz)
    obtain ⟨hu',huz⟩ := mem_iUnion.mp hu
    rw [hp] at hu'
    obtain ⟨n,rfl⟩ := hu'
    exact mem_iUnion.mpr ⟨n,huz,hz⟩
  have hc : ContinuousOn q s := continuousOn_of_forall_continuousAt (fun _ h => (hq _ h).continuousAt)
  rw [← hs]
  refine GeoSignedPush.iUnion ht' (disjoint_disjointed V) (hs.symm ▸ hi)
    (by rw [hs]; exact hc.aemeasurable hm) (fun n => ?_)
  have hsub : T n ⊆ s := (disjointed_subset V n).trans inter_subset_right
  have hsub' : T n ⊆ U (p n) := (disjointed_subset V n).trans inter_subset_left
  obtain ⟨a,ha,he⟩ := hsgn _ (hp' n)
  exact geo_signed_injective μ (ht' n) (fun _ h => (hq _ (hsub h)).differentiableAt)
    ((hinj _ (hp' n)).mono hsub') (hi.mono_set hsub) a ha (fun _ h => he _ (hsub' h))

theorem geo_signed_push (μ : Measure W) [μ.IsAddHaarMeasure]
    (hm : MeasurableSet s) (hq : ∀ x ∈ s, AnalyticAt ℝ q x)
    (hi : IntegrableOn (geoSignedDet q) s μ) :
    GeoSignedPush (μ.restrict s) μ (geoSignedDet q) q := by
  let T := {x | geoSignedDet q x ≠ 0} ∩ s
  have hc : ContinuousOn (geoSignedDet q) s := continuousOn_of_forall_continuousAt fun x hx =>
    ContinuousLinearMap.continuous_det.continuousAt.comp (hq x hx).fderiv.continuousAt
  have ht : MeasurableSet T := by
    have h : MeasurableSet ((Subtype.val : s → W) ⁻¹' {x | geoSignedDet q x ≠ 0}) :=
      (continuousOn_iff_continuous_domRestrict.mp hc).measurable
        (measurableSet_singleton (0:ℝ)).compl
    have he := (MeasurableEmbedding.subtypeVal hm).measurableSet_image' h
    rwa [image_preimage_eq_inter_range,Subtype.range_coe] at he
  refine GeoSignedPush.of_regular (t := T) ?_ ?_
  · rw [Measure.restrict_restrict_of_subset (show T ⊆ s from inter_subset_right)]
    exact geo_signed_push_noncritical μ ht (fun _ h => hq _ h.2)
      (hi.mono_set inter_subset_right) (fun _ h => h.1)
  · filter_upwards [ae_restrict_mem hm] with x hx
    exact fun h => Classical.byContradiction fun hn => h ⟨hn,hx⟩

end
end Bogomolov