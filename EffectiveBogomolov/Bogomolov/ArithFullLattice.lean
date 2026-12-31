import Bogomolov.ArithLatticeDegree

/-! The integral generating lattice in a number-field coordinate chart
has the full expected rational rank. -/
namespace Bogomolov
open Module Matrix Set
noncomputable section
variable {I J K T : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Field K] [NumberField K] [Fintype T]

omit [Fintype I] [NumberField K] in
theorem coefficientColumn_expand {v : J → I → K} (hv : minors v ≠ 0)
    (x : J → K) : ∃ a : J → I, ∃ c : J → K, x = ∑ j, c j • coefficientColumn v (a j) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  let A := pivot v a
  have hn : A.det ≠ 0 := (pivot_det _ _).trans_ne ha
  refine ⟨a,fun j => A.det⁻¹ * A.cramer x j,?_⟩
  have h₁ : ∑ j, A.cramer x j • coefficientColumn v (a j) = A *ᵥ A.cramer x := by
    funext i
    rw [Finset.sum_apply,Matrix.mulVec_apply,dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [mul_smul,← Finset.smul_sum,h₁,Matrix.mulVec_cramer,inv_smul_smul₀ hn]

omit [Fintype I] in
theorem integralColumns_span (w : Basis T ℚ K) {v : J → I → K}
    (hv : minors v ≠ 0) :
    Submodule.span ℚ (Set.range (integralColumns v w)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,c,he⟩ := coefficientColumn_expand hv x
  rw [he]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← w.sum_repr (c j),Finset.sum_smul]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self (f := integralColumns v w) (t,a j)))

theorem columnLattice_rank (w : Basis T ℚ K) {v : J → I → K} (hv : minors v ≠ 0) :
    finrank ℤ (columnLattice v w) = Fintype.card (T × J) := by
  let M := columnLattice v w
  have := columnLattice_finite v w
  let b := finBasis ℤ (columnLattice v w)
  let y := M.subtype ∘ b
  have hi : LinearIndependent ℚ y := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (b.linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr M.subtype_injective))
  have he : Submodule.span ℚ (Set.range y) = ⊤ := by
    apply top_unique
    rw [← integralColumns_span w hv,Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    let z := latticeColumn v w p
    have h₁ : ∑ i, (b.repr z i:ℚ) • y i = integralColumns v w p := by
      have h₂ := congrArg M.subtype (b.sum_repr z)
      rw [map_sum] at h₂
      simp only [map_zsmul] at h₂
      simp only [Int.cast_smul_eq_zsmul,y,Function.comp_apply]
      exact h₂
    rw [← h₁]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  have hl := finrank_eq_card_basis (Basis.span hi)
  rw [he,finrank_top,Fintype.card_fin] at hl
  rw [← hl,← Module.finrank_mul_finrank ℚ K (J → K),finrank_pi,Fintype.card_prod,
    finrank_eq_card_basis w]

def integralBasis (w : Basis T ℚ K) {v : J → I → K} (hv : minors v ≠ 0) :
    Basis (T × J) ℤ (columnLattice v w) := by
  have := columnLattice_finite v w
  exact (finBasis ℤ (columnLattice v w)).reindex
    (Fintype.equivFinOfCardEq (columnLattice_rank w hv).symm).symm

end
end Bogomolov
