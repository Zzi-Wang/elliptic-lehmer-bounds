import Bogomolov.ArithLatticeRank

/-! Selecting small independent vectors directly from a finite
dyadic count. No positivity of the individual slopes is required. -/
namespace Bogomolov
open Module Finset
noncomputable section

theorem arith_layer_profile {r : ℕ} (f : ℕ → ℕ) (h₀ : f 0 = r)
    (hf : ∀ n, f n ≤ r) (n : ℕ) :
    ∃ p : Fin r → ℕ, Antitone p ∧ (∀ i, i.val < f (p i)) ∧
      ∑ k ∈ range n, f k ≤ (∑ i, p i) + r := by
  let S (i : Fin r) := ((range n).filter fun j => i.val < f j)
  let A (i : Fin r) := insert 0 (S i)
  have ha (i : Fin r) : (A i).Nonempty := ⟨0,mem_insert_self _ _⟩
  let p (i : Fin r) := (A i).max' (ha i)
  refine ⟨p,?_,?_,?_⟩
  · intro i j hij
    apply le_max'
    rcases mem_insert.mp ((A j).max'_mem (ha j)) with h|h
    · exact mem_insert.mpr (Or.inl h)
    · obtain ⟨hk,hk'⟩ := mem_filter.mp h
      exact mem_insert_of_mem (mem_filter.mpr ⟨hk,lt_of_le_of_lt hij hk'⟩)
  · intro i
    rcases mem_insert.mp ((A i).max'_mem (ha i)) with h|h
    · unfold p
      rw [h,h₀];exact i.isLt
    · exact (mem_filter.mp h).2
  · have hcard (k : ℕ) : f k = ∑ i : Fin r, if i.val < f k then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i => if i < f k then 1 else 0),
        ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      have h : (range r).filter (fun i => i < f k) = range (f k) := by
        ext i
        rw [mem_filter,mem_range,mem_range,and_iff_right_of_imp (fun h => h.trans_le (hf k))]
      rw [h,card_range]
    have hle (i : Fin r) : (∑ k ∈ range n, if i.val < f k then 1 else 0) ≤ p i + 1 := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      have h : S i ⊆ range (p i+1) := fun j hj =>
        mem_range.mpr (Nat.lt_succ_of_le (le_max' (A i) j (mem_insert_of_mem hj)))
      exact (card_le_card h).trans (card_range _).le
    calc
      ∑ k ∈ range n, f k = ∑ k ∈ range n, ∑ i : Fin r, if i.val < f k then 1 else 0 :=
        Finset.sum_congr rfl (fun k _ => hcard k)
      _ ≤ _ := by
        rw [Finset.sum_comm]
        simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
          using Finset.sum_le_sum (s := univ) (fun i _ => hle i)

theorem arith_select_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (S : Fin r → Set V)
    (h : ∀ i, i.val < finrank K (Submodule.span K (S i))) :
    ∃ x : Fin r → V, LinearIndependent K x ∧ ∀ i, x i ∈ S i := by
  induction r with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨x,hx,hs⟩ := ih (fun i => S i.castSucc) (fun i => h i.castSucc)
    let W := Submodule.span K (Set.range x)
    have h₁ : finrank K W = r := (finrank_eq_card_basis (Basis.span hx)).trans (Fintype.card_fin _)
    have h₂ : ∃ y ∈ S (Fin.last r), y ∉ W := by
      by_contra! he
      have hl : Submodule.span K (S (Fin.last r)) ≤ W := Submodule.span_le.mpr he
      have hd : r < finrank K (Submodule.span K (S (Fin.last r))) := h (Fin.last r)
      exact hd.not_ge ((Submodule.finrank_mono hl).trans h₁.le)
    obtain ⟨y,hy,hy'⟩ := h₂
    refine ⟨Fin.snoc x y,hx.finSnoc hy',fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last];exact hy
    | cast i => rw [Fin.snoc_castSucc];exact hs i

end
end Bogomolov
