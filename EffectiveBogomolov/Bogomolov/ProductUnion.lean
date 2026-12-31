import Bogomolov.ProductPatchImage

/-! Assembling the product integral from countably many disjoint patches. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F]
    {B : Set E} {A : ℕ → Set E} (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hb : (⋃ i, A i) = B)
    (L : planePair E ≃L[ℝ] F) (w : F → ℝ≥0∞) (ν : Measure F)

include ha hd hb in
theorem pairSet_integral_union :
    ∫⁻ z in L '' pairSet B B, w z ∂ν =
      ∑' i, ∑' j, ∫⁻ z in L '' pairSet (A i) (A j), w z ∂ν := by
  have hm {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T) :
      MeasurableSet (L '' pairSet S T) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image' (pairSet_measurable hs ht)
  have hf (S : Set E) : (⋃ i, L '' pairSet (A i) S) = L '' pairSet B S := by
    rw [← image_iUnion,← hb]
    congr 1
    ext z
    simp only [pairSet,mem_iUnion,mem_preimage,mem_prod,exists_and_right]
  have hg (S : Set E) : (⋃ i, L '' pairSet S (A i)) = L '' pairSet S B := by
    rw [← image_iUnion,← hb]
    congr 1
    ext z
    simp only [pairSet,mem_iUnion,mem_preimage,mem_prod,exists_and_left]
  have hd₁ : Pairwise (fun i j => Disjoint (L '' pairSet (A i) B) (L '' pairSet (A j) B)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain rfl := L.injective he
    exact Set.disjoint_left.mp (hd hij) hx.1 hy.1
  have hd₂ (S : Set E) :
      Pairwise (fun i j => Disjoint (L '' pairSet S (A i)) (L '' pairSet S (A j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain rfl := L.injective he
    exact Set.disjoint_left.mp (hd hij) hx.2 hy.2
  have hmB : MeasurableSet B := hb ▸ MeasurableSet.iUnion ha
  rw [← hf B,lintegral_iUnion (fun i => hm (ha i) hmB) hd₁]
  apply tsum_congr
  intro i
  rw [← hg (A i),lintegral_iUnion (fun j => hm (ha i) (ha j)) (hd₂ (A i))]

include ha hd hb in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pairSet_double_union (μ : Measure E) (hfin : μ B ≠ ∞)
    {u : E × E → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x in B, ∫⁻ y in B, u (x,y) ∂μ ∂μ =
      ∑' i, ∑' j, ∫⁻ x in A i, ∫⁻ y in A j, u (x,y) ∂μ ∂μ := by
  have hm (j : ℕ) : Measurable (fun x => ∫⁻ y in A j, u (x,y) ∂μ) := by
    have hsub : A j ⊆ B := hb ▸ subset_iUnion A j
    have _ : IsFiniteMeasure (μ.restrict (A j)) :=
      ⟨by simpa using (measure_mono (μ := μ) hsub).trans_lt hfin.lt_top⟩
    exact hu.lintegral_prod_right'
  rw [← hb,lintegral_iUnion ha hd]
  apply tsum_congr
  intro i
  simp_rw [lintegral_iUnion ha hd]
  exact lintegral_tsum fun j => (hm j).aemeasurable

end
end Bogomolov
