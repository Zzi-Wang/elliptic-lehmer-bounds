import Bogomolov.GeoTanProjection

/-! A measurable choice of a nonzero vector in a finite list, followed
by one explicit Gram–Schmidt step. This avoids using any measurable
selection theorem or regularity assumption on frame choices. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X]

omit [InnerProductSpace ℝ E] in
theorem geo_list_select [MeasurableSpace E] [BorelSpace E]
    {p : ι → X → E} (hp : ∀ i, Measurable (p i)) (s : Finset ι) :
    ∃ u : X → E, Measurable u ∧ ∀ x, (∀ i ∈ s, p i x = 0) ∨
      (u x ≠ 0 ∧ ∃ i ∈ s, p i x = u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,fun _ => Or.inl (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,h⟩ := ih
    have hm : MeasurableSet {x | p i x = 0} := (hp i) (measurableSet_singleton _)
    refine ⟨fun x => if p i x = 0 then u x else p i x,Measurable.ite hm hu (hp i),fun x => ?_⟩
    by_cases he : p i x = 0
    · simp only [ite_eq_left he]
      rcases h x with h|⟨hn,j,hj,hj'⟩
      · exact Or.inl fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ he) (h j)
      · exact Or.inr ⟨hn,j,Finset.mem_insert_of_mem hj,hj'⟩
    · simp only [ite_eq_right he]
      exact Or.inr ⟨he,i,Finset.mem_insert_self _ _,rfl⟩

variable {n : ℕ} {T : Fin n → E} {U : Submodule ℝ E} {v : E}

def geoResidual (T : Fin n → E) (v : E) := v - ∑ i, ⟪T i,v⟫ • T i

theorem geoResidual_mem (hT : ∀ i, T i ∈ U) (hv : v ∈ U) : geoResidual T v ∈ U :=
  U.sub_mem hv (U.sum_mem fun i _ => U.smul_mem _ (hT i))

theorem geoResidual_inner (hT : Orthonormal ℝ T) (v : E) (i : Fin n) :
    ⟪T i,geoResidual T v⟫ = 0 := by
  simp [geoResidual,inner_sub_right,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp hT]

theorem geoResidual_nonzero [FiniteDimensional ℝ E] {p : ι → E} (h : Submodule.span ℝ (range p) = U)
    (hT : Orthonormal ℝ T) (hn : n < finrank ℝ U) :
    ¬ ∀ i, geoResidual T (p i) = 0 := by
  intro hz
  have hsub : U ≤ Submodule.span ℝ (range T) := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := sub_eq_zero.mp (hz i)
    exact he.symm ▸ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)))
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hT.linearIndependent,Fintype.card_fin] at hle
  exact hn.not_ge hle

theorem geo_prepend_orthonormal (hT : Orthonormal ℝ T) (hv : v ≠ 0)
    (h : ∀ i, ⟪T i,v⟫ = 0) :
    Orthonormal ℝ (Fin.cons (‖v‖⁻¹ • v) T : Fin (n+1) → E) := by
  let u := ‖v‖⁻¹ • v
  have hn : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hu (i) : ⟪T i,u⟫ = 0 := by rw [show u = _ from rfl,real_inner_smul_right,h,mul_zero]
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪Fin.cons (α := fun _ => E) u T i,Fin.cons (α := fun _ => E) u T j⟫ = _
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [hn]
  · rename_i k
    rw [Fin.cons_zero,Fin.cons_succ,real_inner_comm,hu,ite_eq_right (Fin.succ_ne_zero k).symm]
  · simp [hu]
  · simp [orthonormal_iff_ite.mp hT]

end
end Bogomolov