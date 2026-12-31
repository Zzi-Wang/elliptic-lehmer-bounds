import Bogomolov.GeoTanPaired
import Mathlib.GroupTheory.Perm.Sign

/-! Positivity of the alternating product of the standard symplectic
form in the paired real orientation. Individual summands are zero
or one. Swapping the two members of a pair preserves each summand. -/
namespace Bogomolov
open Set Equiv
noncomputable section
variable {d : ℕ}

def geoPairValue : GeoPair d → GeoPair d → ℝ
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | _, _ => 0

theorem geoPairValue_reverse (i j : GeoPair d) :
    geoPairValue j i = -geoPairValue i j := by
  cases i <;> cases j <;> simp [geoPairValue,eq_comm] <;> split <;> norm_num

def geoPairTerm (σ : Perm (GeoPair d)) :=
  ((σ.sign:ℤ):ℝ) * ∏ i, geoPairValue (σ (.inl i)) (σ (.inr i))

theorem geoPairTerm_swap (σ : Perm (GeoPair d)) (i : Fin d) :
    geoPairTerm (σ * swap (.inl i) (.inr i)) = geoPairTerm σ := by
  let τ := σ * swap (.inl i) (.inr i)
  let g := fun (p : Perm (GeoPair d)) j => geoPairValue (p (.inl j)) (p (.inr j))
  have he : (∏ j ∈ Finset.univ.erase i, g τ j) = ∏ j ∈ Finset.univ.erase i, g σ j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have h := (Finset.mem_erase.mp hj).1
    simp [g,τ,swap_apply_def,h]
  have hi : g τ i = -g σ i := by
    simp only [g,τ,Perm.mul_apply,swap_apply_left,swap_apply_right]
    exact geoPairValue_reverse _ _
  have hs : τ.sign = -σ.sign := by simp [τ]
  change ((τ.sign:ℤ):ℝ) * ∏ j, g τ j = ((σ.sign:ℤ):ℝ) * ∏ j, g σ j
  rw [← Finset.mul_prod_erase _ (g τ) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (g σ) (Finset.mem_univ i),hi,he,hs]
  simp

theorem geoPairTerm_aligned (σ : Perm (GeoPair d))
    (h : ∀ i : Fin d, ∃ j, σ (.inl i) = .inl j ∧ σ (.inr i) = .inr j) :
    geoPairTerm σ = 1 := by
  choose p hp hq using h
  have hi : Function.Injective p := fun i j hij => Sum.inl_injective
    (σ.injective ((hp i).trans ((congrArg Sum.inl hij).trans (hp j).symm)))
  let e : Perm (Fin d) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  have he : σ = Equiv.sumCongr e e := by
    ext i
    cases i with
    | inl i => exact hp i
    | inr i => exact hq i
  have hs : σ.sign = 1 := by
    rw [he,Perm.sign_sumCongr]
    rcases Int.units_eq_one_or e.sign with h|h <;> rw [h] <;> simp
  simp [geoPairTerm,hs,hp,hq,geoPairValue]

theorem geoPairTerm_nonneg (σ : Perm (GeoPair d)) : 0 ≤ geoPairTerm σ := by
  let P := fun (p : Perm (GeoPair d)) i =>
    ∃ j, p (.inl i) = .inl j ∧ p (.inr i) = .inr j
  suffices ∀ t : Finset (Fin d), ∀ p : Perm (GeoPair d),
      (∀ i ∉ t, P p i) → 0 ≤ geoPairTerm p from this .univ σ (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro p hp
    rw [geoPairTerm_aligned p (fun i => hp i (Finset.notMem_empty _))]
    exact zero_le_one
  | @insert i t _ ih =>
    intro p hp
    by_cases h : P p i
    · exact ih p (fun j hj => if h' : j = i then h'.symm ▸ h else
        hp j (by simp [h',hj]))
    by_cases he : geoPairValue (p (.inl i)) (p (.inr i)) = 0
    · rw [geoPairTerm,Finset.prod_eq_zero (Finset.mem_univ i) he,mul_zero]
    have hh : ∃ j, p (.inl i) = .inr j ∧ p (.inr i) = .inl j := by
      cases ha : p (.inl i) with
      | inl j =>
        cases hb : p (.inr i) with
        | inl k => simp [ha,hb,geoPairValue] at he
        | inr k =>
          have hjk : j = k := by by_contra hn; simp [ha,hb,geoPairValue,hn] at he
          exact (h ⟨j,ha,hb.trans (congrArg _ hjk.symm)⟩).elim
      | inr j =>
        cases hb : p (.inr i) with
        | inl k =>
          have hjk : j = k := by by_contra hn; simp [ha,hb,geoPairValue,hn] at he
          exact ⟨j,rfl,congrArg _ hjk.symm⟩
        | inr k => simp [ha,hb,geoPairValue] at he
    rw [← geoPairTerm_swap p i]
    apply ih
    intro j hj
    by_cases h' : j = i
    · subst j
      obtain ⟨k,hk,hk'⟩ := hh
      exact ⟨k,by simp [hk'],by simp [hk]⟩
    · simpa [P,swap_apply_def,h'] using hp j (by simp [h',hj])

def geoOrientationFactor (d : ℕ) := ∑ σ : Perm (GeoPair d), geoPairTerm σ

theorem geoOrientationFactor_pos (d : ℕ) : 0 < geoOrientationFactor d := by
  exact Finset.sum_pos' (fun σ _ => geoPairTerm_nonneg σ)
    ⟨1,Finset.mem_univ _,by rw [geoPairTerm_aligned 1 (fun i => ⟨i,rfl,rfl⟩)]; exact zero_lt_one⟩

end
end Bogomolov