import Bogomolov.ArithGridSection
import Bogomolov.ArithGridLead

/-! Substitution of the first degree by a nonnegative linear
combination of the two original degrees. -/
namespace Bogomolov
open Filter Function Finset
noncomputable section

def gridTransform (d : Grid) (k : Grid) : Grid := (d.1*k.1,d.2*k.1+k.2)

theorem gridTransform_tendsto {d : Grid} (hd : 0 < d.1) :
    Tendsto (gridTransform d) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ gridTransform d k from
    ⟨Nat.le_mul_of_pos_left _ hd,Nat.le_add_left _ _⟩) tendsto_id

theorem gridDiff_compose {p : Grid → Grid} {d e : Grid}
    (h : ∀ k, p (k+d) = p k+e) (H : Grid → ℤ) (n : ℕ) :
    gridDiff d n (H ∘ p) = gridDiff e n H ∘ p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [gridDiff_succ,Function.comp_apply,gridDiff_succ,ih,Function.comp_apply,
      Function.comp_apply,h]

theorem mixedDiff_transform (H : Grid → ℤ) (d : Grid) (i j : ℕ) :
    mixedDiff (H ∘ gridTransform d) i j =
      gridDiff d i (gridDiff gridY j H) ∘ gridTransform d := by
  have hY (k : Grid) : gridTransform d (k+gridY) = gridTransform d k+gridY := by
    ext <;> simp [gridTransform,gridY,Nat.add_assoc]
  have hX (k : Grid) : gridTransform d (k+gridX) = gridTransform d k+d := by
    ext <;> simp [gridTransform,gridX,Nat.mul_succ]
    omega
  rw [mixedDiff,gridDiff_compose hY,gridDiff_compose hX]

theorem mixedDiff_vertical (H : Grid → ℤ) (i j k : ℕ) :
    mixedDiff (gridDiff gridY j H) i k = mixedDiff H i (k+j) := by
  unfold mixedDiff gridDiff
  rw [iterate_add_apply]

theorem GridOrder.vertical {H : Grid → ℤ} {r n : ℕ} (h : GridOrder H (r+n)) :
    GridOrder (gridDiff gridY n H) r := by
  intro i j he
  rw [mixedDiff_vertical]
  exact h _ _ (by omega)

theorem gridValue_eventual {H : Grid → ℤ} {a : ℤ} (h : ∀ᶠ k in atTop, H k = a) :
    gridValue H = a := by
  classical
  have he : ∃ a, ∀ᶠ k in atTop, H k = a := ⟨a,h⟩
  rw [gridValue,dite_eq_left he]
  obtain ⟨_,hx,hy⟩ := (he.choose_spec.and h).exists
  exact hx.symm.trans hy

theorem GridOrder.transform_lead {H : Grid → ℤ} {i j : ℕ}
    (h : GridOrder H (i+j+1)) {d : Grid} (hd : 0 < d.1) :
    mixedLead (H ∘ gridTransform d) i j =
      ∑ k ∈ range (i+1), (i.choose k:ℤ)*d.1^k*d.2^(i-k)*mixedLead H k (i-k+j) := by
  have h' : GridOrder (gridDiff gridY j H) (i+1) :=
    GridOrder.vertical (by rwa [show i+1+j = i+j+1 by omega])
  have he : ∀ᶠ k in atTop, mixedDiff (H ∘ gridTransform d) i j k =
      gridLead (gridDiff gridY j H) i d := by
    rw [mixedDiff_transform]
    exact (gridTransform_tendsto hd).eventually (h'.direction d)
  rw [mixedLead,gridValue_eventual he,gridLead]
  simp only [mixedLead,mixedDiff_vertical]

theorem GridOrder.transform {H : Grid → ℤ} {r : ℕ}
    (h : GridOrder H r) {d : Grid} (hd : 0 < d.1) :
    GridOrder (H ∘ gridTransform d) r := by
  intro i j he
  have hn : GridOrder (gridDiff gridY j H) (i+1) :=
    GridOrder.vertical (by rw [show i+1+j = r+1 by omega];exact h.succ)
  rw [mixedDiff_transform]
  refine (gridTransform_tendsto hd).eventually (p := fun k =>
    gridDiff d i (gridDiff gridY j H) k = 0) ?_
  have h₀ : gridLead (gridDiff gridY j H) i d = 0 := by
    apply sum_eq_zero
    intro k hk
    have hki : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mixedLead,mixedDiff_vertical,gridValue_eventual (h k (i-k+j) (by omega)),mul_zero]
  exact (hn.direction d).mono fun _ hk => hk.trans h₀

end
end Bogomolov
