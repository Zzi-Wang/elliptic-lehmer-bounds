import Bogomolov.GeoTanGreedy

/-! Orthonormal pairs for an orthogonal complex structure. Both
members of a pair are inserted at every Gram–Schmidt step. -/
namespace Bogomolov
open Set Module
open scoped RealInnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E ≃ₗᵢ[ℝ] E) {n : ℕ} {v : E} {T : Fin n → E}

abbrev GeoPair (n : ℕ) := Fin n ⊕ Fin n

def geoPairFrame (T : Fin n → E) : GeoPair n → E := Sum.elim T (J ∘ T)

theorem geoPairFrame_rotate (hJ : ∀ x, J (J x) = -x) (T : Fin n → E) (i : GeoPair n) :
    ∃ j : GeoPair n, ∃ c : ℝ, J (geoPairFrame J T i) = c • geoPairFrame J T j := by
  cases i with
  | inl i => exact ⟨.inr i,1,(one_smul ℝ _).symm⟩
  | inr i => exact ⟨.inl i,-1,(hJ _).trans (neg_one_smul ℝ _).symm⟩

theorem geoPairFrame_iff :
    Orthonormal ℝ (geoPairFrame J T) ↔ Orthonormal ℝ T ∧ ∀ i j, ⟪T i,J (T j)⟫ = 0 := by
  constructor
  · intro h
    exact ⟨h.comp Sum.inl Sum.inl_injective,fun i j => h.2 (show Sum.inl i ≠ Sum.inr j by simp)⟩
  · rintro ⟨h,he⟩
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i <;> cases j
    · simp [geoPairFrame,orthonormal_iff_ite.mp h]
    · simp [geoPairFrame,he]
    · simp [geoPairFrame]
      rw [real_inner_comm,he]
    · simp [geoPairFrame,J.inner_map_map,orthonormal_iff_ite.mp h]

theorem geoJ_skew (hJ : ∀ x, J (J x) = -x) (x y : E) :
    ⟪J x,y⟫ = -⟪x,J y⟫ := by
  have h := J.inner_map_map x (J y)
  rw [hJ,inner_neg_right] at h
  linarith

theorem geo_pair_prepend (hJ : ∀ x, J (J x) = -x)
    (hT : Orthonormal ℝ (geoPairFrame J T)) (hv : v ≠ 0)
    (h : ∀ i, ⟪geoPairFrame J T i,v⟫ = 0) :
    Orthonormal ℝ (geoPairFrame J (Fin.cons (‖v‖⁻¹ • v) T)) := by
  obtain ⟨ho,he⟩ := (geoPairFrame_iff J).mp hT
  refine (geoPairFrame_iff J).mpr
    ⟨geo_prepend_orthonormal ho hv (fun i => h (.inl i)),?_⟩
  let u := ‖v‖⁻¹ • v
  have hu (i) : ⟪J (T i),u⟫ = 0 := by
    rw [show u = ‖v‖⁻¹ • v from rfl,real_inner_smul_right,
      show ⟪J (T i),v⟫ = 0 from h (.inr i),mul_zero]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · change ⟪u,J u⟫ = 0
    linarith [geoJ_skew J hJ u u,real_inner_comm u (J u)]
  · rename_i j
    exact (real_inner_comm _ _).trans (hu j)
  · rename_i i
    exact neg_eq_zero.mp ((geoJ_skew J hJ (T i) u).symm.trans (hu i))
  · exact he _ _

variable [FiniteDimensional ℝ E] {U : Submodule ℝ E}

def geoPairResidual (T : Fin n → E) (v : E) :=
  v - ∑ i, ⟪geoPairFrame J T i,v⟫ • geoPairFrame J T i

omit [FiniteDimensional ℝ E] in
theorem geoPairResidual_inner (hT : Orthonormal ℝ (geoPairFrame J T)) (v : E) (i : GeoPair n) :
    ⟪geoPairFrame J T i,geoPairResidual J T v⟫ = 0 := by
  rw [geoPairResidual,inner_sub_right,inner_sum]
  simp [real_inner_smul_right,orthonormal_iff_ite.mp hT,-Fintype.sum_sum_type]

theorem geoPairResidual_nonzero {p : ι → E} (h : Submodule.span ℝ (range p) = U)
    (hT : Orthonormal ℝ (geoPairFrame J T)) (hn : 2*n < finrank ℝ U) :
    ¬ ∀ i, geoPairResidual J T (p i) = 0 := by
  intro hz
  have hsub : U ≤ Submodule.span ℝ (range (geoPairFrame J T)) := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := sub_eq_zero.mp (hz i)
    exact he.symm ▸ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)))
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hT.linearIndependent,Fintype.card_sum,Fintype.card_fin,← two_mul] at hle
  exact hn.not_ge hle

end
end Bogomolov