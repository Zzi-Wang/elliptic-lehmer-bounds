import Bogomolov.GeoTanPaired
import Bogomolov.GeoTanMeasurableFrame

/-! Measurable complex-oriented frames for almost everywhere
invariant real tangent planes. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] (J : E ≃ₗᵢ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem geoPairFrame_measurable {n : ℕ} {T : X → Fin n → E}
    (hm : ∀ i, Measurable (fun x => T x i)) (j : GeoPair n) :
    Measurable (fun x => geoPairFrame J (T x) j) := by
  cases j with
  | inl i => exact hm i
  | inr i => exact J.continuous.measurable.comp (hm i)

theorem geo_paired_list (hJ : ∀ x, J (J x) = -x) {p : ι → X → E}
    (hp : ∀ i, Measurable (p i)) (n : ℕ) :
    ∃ T : X → Fin n → E, (∀ k, Measurable fun x => T x k) ∧
      ∀ x, ∀ U : Submodule ℝ E, Submodule.span ℝ (range (fun i => p i x)) = U →
        (∀ y ∈ U, J y ∈ U) → 2*n ≤ finrank ℝ U →
        Orthonormal ℝ (geoPairFrame J (T x)) ∧ ∀ k, geoPairFrame J (T x) k ∈ U := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun k => Fin.elim0 k,fun x _ _ _ _ => ?_⟩
    exact ⟨⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,fun k => isEmptyElim k⟩
  | succ n ih =>
    obtain ⟨T,hT,h⟩ := ih
    let r := fun i x => geoPairResidual J (T x) (p i x)
    have hm (i) : Measurable (r i) := by
      have hV := geoPairFrame_measurable J hT
      unfold r geoPairResidual
      fun_prop
    obtain ⟨u,hu,hs⟩ := geo_list_select hm Finset.univ
    let v := fun x => ‖u x‖⁻¹ • u x
    have hv : Measurable v := hu.norm.inv.smul hu
    refine ⟨fun x => Fin.cons (v x) (T x),?_,fun x U hx hU hn => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => exact hT i
    · obtain ⟨ho,hmem⟩ := h x U hx hU (by omega)
      have hnz := geoPairResidual_nonzero J hx ho (by omega)
      obtain ⟨hne,i,_,he⟩ := (hs x).resolve_left (fun hz => hnz fun j => hz j (Finset.mem_univ _))
      have hi : p i x ∈ U := hx ▸ Submodule.subset_span (mem_range_self i)
      have hu' : u x ∈ U := by
        rw [← he]
        exact U.sub_mem hi (U.sum_mem fun j _ => U.smul_mem _ (hmem j))
      refine ⟨geo_pair_prepend J hJ ho hne (fun j => ?_),?_⟩
      · rw [← he]
        exact geoPairResidual_inner J ho _ _
      · have hm' (j : Fin (n+1)) :
            Fin.cons (α := fun _ => E) (v x) (T x) j ∈ U := by
          cases j using Fin.cases with
          | zero => exact U.smul_mem _ hu'
          | succ j => exact hmem (.inl j)
        rintro (j|j)
        · exact hm' j
        · exact hU _ (hm' j)

theorem geo_paired_frame (hJ : ∀ x, J (J x) = -x) {μ : Measure X}
    {V : X → Submodule ℝ E} {n : ℕ}
    (h : ∀ v, AEMeasurable (fun x => (V x).starProjection v) μ)
    (hr : ∀ᵐ x ∂μ, finrank ℝ (V x) = 2*n ∧ ∀ y ∈ V x, J y ∈ V x) :
    ∃ T : X → Fin n → E, (∀ k, Measurable fun x => T x k) ∧
      ∀ᵐ x ∂μ, Orthonormal ℝ (geoPairFrame J (T x)) ∧
        Submodule.span ℝ (range (geoPairFrame J (T x))) = V x := by
  let b := stdOrthonormalBasis ℝ E
  let p := fun i => (h (b i)).mk _
  have hm (i) : Measurable (p i) := (h (b i)).measurable_mk
  have hp : ∀ᵐ x ∂μ, ∀ i, p i x = (V x).starProjection (b i) :=
    ae_all_iff.mpr fun i => (h (b i)).ae_eq_mk.symm
  obtain ⟨T,hT,he⟩ := geo_paired_list J hJ hm n
  refine ⟨T,hT,?_⟩
  filter_upwards [hp,hr] with x hx hn
  have hs : Submodule.span ℝ (range (fun i => p i x)) = V x := by
    rw [show (fun i => p i x) = (V x).starProjection.toLinearMap ∘ b from funext hx,
      range_comp,← Submodule.map_span,show Submodule.span ℝ (range b) = ⊤ from b.toBasis.span_eq,
      ← LinearMap.range_eq_map,Submodule.range_starProjection]
  obtain ⟨ho,hmem⟩ := he _ _ hs hn.2 hn.1.ge
  refine ⟨ho,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (range_subset_iff.mpr hmem)) ?_⟩
  rw [finrank_span_eq_card ho.linearIndependent,Fintype.card_sum,Fintype.card_fin,← two_mul,hn.1]

end
end Bogomolov