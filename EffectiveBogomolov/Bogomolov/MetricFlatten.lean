import Bogomolov.MetricShifts

/-! A common finite average of translates makes any finite family of
trigonometric polynomials constant. Repetitions are allowed. Both signs
of the translating vectors work simultaneously. -/

open Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : ℕ} {s : Fin n → E} {t : Fin m → E} {f : E → ℝ} {Γ : AddSubgroup E}

def ShiftConstant (s : Fin n → E) (f : E → ℝ) : Prop :=
  ∀ r : ℝ, r = 1 ∨ r = -1 → ∀ x y : E,
    (∑ i, f (x + r • s i)) = ∑ i, f (y + r • s i)

def shiftConvolution (s : Fin n → E) (t : Fin m → E) (j : Fin (n*m)) :=
  s (finProdFinEquiv.symm j).1 + t (finProdFinEquiv.symm j).2

theorem shiftConvolution_sum (s : Fin n → E) (t : Fin m → E)
    (f : E → ℝ) (r : ℝ) (x : E) :
    (∑ i, f (x + r • shiftConvolution s t i)) = ∑ j, ∑ k, f (x + r • s j + r • t k) := by
  rw [← finProdFinEquiv.sum_comp (fun i => f (x + r • shiftConvolution s t i)),
    Fintype.sum_prod_type]
  simp [shiftConvolution,smul_add,add_assoc]

theorem ShiftConstant.left (h : ShiftConstant s f) (t : Fin m → E) :
    ShiftConstant (shiftConvolution s t) f := by
  intro r hr x y
  rw [shiftConvolution_sum,shiftConvolution_sum,Finset.sum_comm,Finset.sum_comm (s := Finset.univ)
    (f := fun j k => f (y + r • s j + r • t k))]
  simp_rw [add_right_comm x (r • s _),add_right_comm y (r • s _)]
  exact Finset.sum_congr rfl fun _ _ => h r hr _ _

theorem ShiftConstant.right (h : ShiftConstant t f) (s : Fin n → E) :
    ShiftConstant (shiftConvolution s t) f := by
  intro r hr x y
  rw [shiftConvolution_sum,shiftConvolution_sum]
  exact Finset.sum_congr rfl fun _ _ => h r hr _ _

theorem Trig.shift_constant (hf : Trig Γ f) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → E, ShiftConstant s f := by
  induction hf with
  | @mode k _ a =>
    by_cases hk : k = 0
    · exact ⟨1,one_pos,fun _ => 0,by simp [ShiftConstant,wave,hk]⟩
    let u := (π / ‖k‖^2) • k
    have hu : ⟪k,u⟫ = π := by
      unfold u
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
    let s : Fin 2 → E := ![0,u]
    refine ⟨2,by decide,s,fun r hr x y => ?_⟩
    have he (z : E) : (∑ i, wave k a (z+r • s i)) = 0 := by
      simp only [Fin.sum_univ_two,s,Matrix.cons_val_zero,Matrix.cons_val_one,inner_zero_right,
        mul_zero,add_zero,wave,inner_add_right,real_inner_smul_right,hu]
      rw [add_right_comm ⟪k,z⟫ (r * π)]
      rcases hr with rfl|rfl
      · rw [one_mul,Real.cos_add_pi,add_neg_cancel]
      · rw [neg_one_mul,← sub_eq_add_neg,Real.cos_sub_pi,add_neg_cancel]
    rw [he,he]
  | add _ _ ha hb =>
    obtain ⟨n,hn,s,hs⟩ := ha
    obtain ⟨m,hm,t,ht⟩ := hb
    refine ⟨n*m,mul_pos hn hm,shiftConvolution s t,fun r hr x y => ?_⟩
    simp only [Finset.sum_add_distrib]
    rw [(hs.left t) r hr x y,(ht.right s) r hr x y]
  | scale c _ h =>
    obtain ⟨n,hn,s,hs⟩ := h
    exact ⟨n,hn,s,fun r hr x y => by simp only [← Finset.mul_sum,hs r hr x y]⟩

theorem common_shift_constant [Fintype ι] {f : ι → E → ℝ}
    (hf : ∀ i, Trig Γ (f i)) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ s : Fin n → E, ∀ i, ShiftConstant s (f i) := by
  classical
  have h (S : Finset ι) :
      ∃ n : ℕ, N < n ∧ ∃ s : Fin n → E, ∀ i ∈ S, ShiftConstant s (f i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨N+1,Nat.lt_succ_self _,fun _ => 0,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨n,hn,s,hs⟩ := ih
      obtain ⟨m,hm,t,ht⟩ := (hf i).shift_constant
      refine ⟨n*m,hn.trans_le (Nat.le_mul_of_pos_right _ hm),shiftConvolution s t,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h'
      · exact ht.right s
      · exact (hs j h').left t
  obtain ⟨n,hn,s,hs⟩ := h Finset.univ
  exact ⟨n,hn,s,fun i => hs i (Finset.mem_univ _)⟩

end
end Bogomolov
