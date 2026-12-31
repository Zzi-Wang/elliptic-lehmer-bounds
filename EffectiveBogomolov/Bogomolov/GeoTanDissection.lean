import Bogomolov.GeoTanComplexPatch

/-! A disjoint countable Borel partition of an arbitrary measurable
subset of the regular lift. The same holomorphic parametrization
extends to an open neighbourhood of each parameter piece. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} {B : Set E}

structure GeoDissection (S : Set A) (B : Set E) where
  chart : ℕ → GeoLiftPatch D e S
  piece : ℕ → Set (GeoParam (dimension P S))
  measurable : ∀ n, MeasurableSet (piece n)
  withinChart : ∀ n, piece n ⊆ (chart n).window
  imageMeasurable : ∀ n, MeasurableSet ((chart n).param '' piece n)
  disjoint : Pairwise (fun i j => Disjoint ((chart i).param '' piece i) ((chart j).param '' piece j))
  cover : (⋃ n, (chart n).param '' piece n) = B

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem geoRegular_nonempty (hs : IntegralProper P S) :
    (geoPeriodicLift D e (geoRegular P S)).Nonempty := by
  let _ := zariski P
  have h := hs.integral.1.mono (geoRegularOpen_dense D.closed D.nonzero hs.integral hs.closed)
  obtain ⟨b,hb⟩ := h
  obtain ⟨x,_,hx⟩ := mem_closure_iff.mp hb _ isOpen_univ (mem_univ _)
  obtain ⟨a,rfl⟩ := geoUniform_surjective D e x
  exact ⟨a,geoRegularOpen_subset P S hx⟩

theorem geo_dissection (hs : IntegralProper P S) (hm : MeasurableSet B)
    (hr : B ⊆ geoPeriodicLift D e (geoRegular P S)) :
    Nonempty (GeoDissection D e S B) := by
  classical
  let R := geoPeriodicLift D e (geoRegular P S)
  obtain ⟨a,ha⟩ := geoRegular_nonempty D e hs
  have _ : Nonempty (GeoLiftPatch D e S) := (geo_complex_patch D e hs ha).nonempty
  choose! C U hU hmem hsub using fun x (hx : x ∈ R) => geo_complex_patch D e hs hx
  obtain ⟨t,ht,ht',hc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := R) (f := U) (fun x hx => mem_nhdsWithin_of_mem_nhds ((hU x hx).mem_nhds (hmem x hx)))
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hc ha)
  obtain ⟨hu',_⟩ := mem_iUnion.mp hu
  obtain ⟨p,hp⟩ := ht'.exists_eq_range ⟨u,hu'⟩
  have hp' (n) : p n ∈ R := ht (hp.symm ▸ mem_range_self n)
  let V := fun n => U (p n) ∩ B
  let W := disjointed V
  have hW (n) : MeasurableSet (W n) := MeasurableSet.disjointed
    (f := V) (fun i => (hU _ (hp' i)).measurableSet.inter hm) n
  let F := fun n => C (p n)
  let Z := fun n => (F n).param ⁻¹' W n ∩ (F n).window
  have hZ (n) : MeasurableSet (Z n) := geo_preimage_measurable (F n).isOpen.measurableSet
    (continuousOn_of_forall_continuousAt fun x hx => ((F n).smooth hx).continuousAt) (hW n)
  have he (n) : (F n).param '' Z n = W n := by
    unfold Z
    rw [image_preimage_inter]
    apply inter_eq_left.mpr
    intro y hy
    obtain ⟨hu,hb⟩ := disjointed_subset V n hy
    exact hsub _ (hp' n) ⟨hu,(hr hb).1⟩
  refine ⟨F,Z,hZ,fun n => inter_subset_right,fun n => (he n).symm ▸ hW n,?_,?_⟩
  · intro i j hij
    rw [he,he]
    exact disjoint_disjointed V hij
  · simp_rw [he]
    unfold W
    rw [iUnion_disjointed]
    refine le_antisymm (iUnion_subset (fun _ => inter_subset_right)) ?_
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hc (hr hy))
    obtain ⟨hx',hxy⟩ := mem_iUnion.mp hx
    rw [hp] at hx'
    obtain ⟨n,rfl⟩ := hx'
    exact mem_iUnion.mpr ⟨n,hxy,hy⟩

end
end Bogomolov