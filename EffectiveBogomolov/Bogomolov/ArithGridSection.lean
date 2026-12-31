import Bogomolov.ArithSliceEstimate

/-! Order and leading coefficients after a cut. -/
namespace Bogomolov
open Filter Set
noncomputable section

variable {G H : Grid → ℤ} {n : ℕ}

theorem gridValue_congr (h : H =ᶠ[atTop] G) : gridValue H = gridValue G := by
  classical
  have e (a : ℤ) : (∀ᶠ k in atTop, H k = a) ↔ (∀ᶠ k in atTop, G k = a) := by
    exact ⟨fun ha => (h.and ha).mono fun _ he => he.1.symm.trans he.2,
      fun ha => (h.and ha).mono fun _ he => he.1.trans he.2⟩
  unfold gridValue
  split
  · rename_i h'
    have h'' : ∃ a, ∀ᶠ k in atTop, G k = a := (exists_congr e).mp h'
    rw [dite_eq_left h'']
    obtain ⟨_,he,hf⟩ := (((e _).mp h'.choose_spec).and h''.choose_spec).exists
    exact he.symm.trans hf
  · rename_i h'
    rw [dite_eq_right (mt (exists_congr e).mpr h')]

theorem gridValue_shift (H : Grid → ℤ) (d : Grid) :
    gridValue (fun k => H (k+d)) = gridValue H := by
  classical
  have e (a : ℤ) : (∀ᶠ k in atTop, H (k+d) = a) ↔ (∀ᶠ k in atTop, H k = a) :=
    grid_shift_eventually d (p := fun k => H k = a)
  unfold gridValue
  split
  · rename_i h'
    have h'' : ∃ a, ∀ᶠ k in atTop, H k = a := (exists_congr e).mp h'
    rw [dite_eq_left h'']
    obtain ⟨_,he,hf⟩ := (((e _).mp h'.choose_spec).and h''.choose_spec).exists
    exact he.symm.trans hf
  · rename_i h'
    rw [dite_eq_right (mt (exists_congr e).mpr h')]

theorem mixedDiff_congr (h : H =ᶠ[atTop] G) (i j : ℕ) :
    mixedDiff H i j =ᶠ[atTop] mixedDiff G i j :=
  gridDiff_congr (gridDiff_congr h gridY j) gridX i

theorem mixedDiff_restrict (h : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H)
    (i j : ℕ) :
    (fun k => mixedDiff G i j (k+gridY)) =ᶠ[atTop] mixedDiff H i (j+1) := by
  have h' := mixedDiff_congr h i j
  rw [mixedDiff_right] at h'
  exact h'.mono fun k hk => (mixedDiff_shift G i j gridY k).symm.trans hk

theorem mixedLead_restrict (h : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H)
    (i j : ℕ) :
    mixedLead G i j = mixedLead H i (j+1) :=
  (gridValue_shift _ _).symm.trans (gridValue_congr (mixedDiff_restrict h i j))

theorem GridOrder.restrict (h : GridOrder H (n+1))
    (he : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H) : GridOrder G n := by
  intro i j hij
  apply (grid_shift_eventually gridY).mp
  filter_upwards [mixedDiff_restrict he i j,h i (j+1) (by omega)] with k hk hk'
  exact hk.trans hk'

theorem GridOrder.linear (h : GridOrder H 2) :
    ∃ d : ℤ, ∀ᶠ k in atTop, H k = mixedLead H 1 0 * k.1 + mixedLead H 0 1 * k.2 + d := by
  have hx : ∀ᶠ k in atTop, fwdDiff gridX H k = mixedLead H 1 0 := h.top (i := 1) (j := 0) rfl
  have hy : ∀ᶠ k in atTop, fwdDiff gridY H k = mixedLead H 0 1 := h.top (i := 0) (j := 1) rfl
  obtain ⟨M,hM⟩ := (grid_steps hx hy).exists
  refine ⟨H M - mixedLead H 1 0*M.1 - mixedLead H 0 1*M.2,?_⟩
  filter_upwards [eventually_ge_atTop M] with k hk
  have he : M+(k-M) = k := Prod.ext (Nat.add_sub_of_le hk.1) (Nat.add_sub_of_le hk.2)
  have e := hM (k-M)
  rw [he,Prod.fst_sub,Prod.snd_sub,Nat.cast_sub hk.1,Nat.cast_sub hk.2] at e
  linarith

theorem GridOrder.section_affine (h : GridOrder H 3)
    (he : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H) :
    ∃ d : ℤ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      G (i,j) = mixedLead H 1 1 * i + mixedLead H 0 2 * j + d := by
  obtain ⟨d,hd⟩ := (h.restrict he).linear
  rw [mixedLead_restrict he,mixedLead_restrict he] at hd
  obtain ⟨k,hk⟩ := eventually_atTop.mp hd
  exact ⟨d,max k.1 k.2,fun i hi j hj => hk (i,j)
    ⟨(le_max_left _ _).trans hi,(le_max_right _ _).trans hj⟩⟩

end
end Bogomolov
