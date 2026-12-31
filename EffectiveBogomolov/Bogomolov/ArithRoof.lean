import Bogomolov.ArithRadial
import Mathlib.Data.Fin.Tuple.Sort

/-! Exact determinant of the toric monomial norms for an integral
piecewise linear semipositive metric on the projective line. -/
namespace Bogomolov
open Finset
noncomputable section

variable {n : ℕ} {I : Type*} [Fintype I]

def toricWeight (s : I → ℝ) (c x : ℝ) := c + ∑ i, max (s i) x

/-- The negative logarithm of the radial supremum norm of X^k. -/
def toricRoof (s : I → ℝ) (c : ℝ) (k : ℕ) := ⨅ x : ℝ, toricWeight s c x - k*x

theorem arith_count_lt {k : ℕ} (hk : k ≤ n) (x : ℝ) :
    (∑ i : Fin n, if i.val < k then x else 0) = k * x := by
  have he : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then x else 0),← sum_filter,
    he,sum_const,card_range,nsmul_eq_mul]

theorem arith_knot_split {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ} (hk : k ≤ n) :
    ∃ x : ℝ, ∀ i : Fin n, (i.val < k → s i ≤ x) ∧ (k ≤ i.val → x ≤ s i) := by
  by_cases h : k < n
  · refine ⟨s ⟨k,h⟩,fun i => ⟨fun hi => hs (le_of_lt hi),fun hi => hs hi⟩⟩
  · by_cases hn : 0 < n
    · refine ⟨s ⟨n-1,by omega⟩,fun i => ⟨fun _ => hs ?_,fun hi => ?_⟩⟩
      · exact Fin.le_def.mpr (by simp;omega)
      · omega
    · exact ⟨0,fun i => by omega⟩

theorem toricRoof_min_sorted {s : Fin n → ℝ} (hs : Monotone s) (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    IsLeast (Set.range (fun x => toricWeight s c x - k*x))
      (c + ∑ i : Fin n, if k ≤ i.val then s i else 0) := by
  constructor
  · obtain ⟨x,hx⟩ := arith_knot_split hs hk
    refine ⟨x,?_⟩
    simp only [toricWeight]
    rw [← arith_count_lt hk,add_sub_assoc,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge i.val k with hi|hi
    · rw [ite_eq_left hi,ite_eq_right hi.not_ge,max_eq_right ((hx i).1 hi),sub_self]
    · rw [ite_eq_right hi.not_gt,ite_eq_left hi,max_eq_left ((hx i).2 hi),sub_zero]
  · rintro _ ⟨x,rfl⟩
    simp only [toricWeight]
    rw [← arith_count_lt hk,add_sub_assoc,← sum_sub_distrib]
    apply add_le_add le_rfl
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> grind

theorem toricRoof_sorted {s : Fin n → ℝ} (hs : Monotone s) (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    toricRoof s c k = c + ∑ i : Fin n, if k ≤ i.val then s i else 0 := by
  exact (toricRoof_min_sorted hs c hk).csInf_eq

theorem arith_knot_count (i : Fin n) (x : ℝ) :
    (∑ k ∈ range (n+1), if k ≤ i.val then x else 0) = ((i.val:ℝ)+1)*x := by
  have he : (range (n+1)).filter (fun k => k ≤ i.val) = range (i.val+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

theorem arith_max_sum {s : Fin n → ℝ} (hs : Monotone s) :
    (∑ i, ∑ j, max (s i) (s j)) = ∑ i, (2*(i.val:ℝ)+1)*s i := by
  have he (i j : Fin n) : max (s i) (s j) =
      (if j.val < i.val then s i else 0) + (if i ≤ j then s j else 0) := by
    rcases le_or_gt i j with h|h
    · rw [max_eq_right (hs h),ite_eq_right (Fin.le_def.mp h).not_gt,ite_eq_left h,zero_add]
    · rw [max_eq_left (hs h.le),ite_eq_left (Fin.lt_def.mp h),
        ite_eq_right h.not_ge,add_zero]
  simp_rw [he,sum_add_distrib]
  rw [sum_comm (f := fun i j => if i ≤ j then s j else 0),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : univ.filter (fun j => j ≤ i) = Iic i := by ext;simp
  rw [arith_count_lt i.isLt.le,← sum_filter,h,sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_succ]
  ring


theorem toricRoof_sum_sorted {s : Fin n → ℝ} (hs : Monotone s) (c : ℝ) :
    2 * (∑ k ∈ range (n+1), toricRoof s c k) =
      2 * ((n:ℝ)+1) * c + (∑ i, ∑ j, max (s i) (s j)) + ∑ i, s i := by
  rw [sum_congr rfl (fun k hk => toricRoof_sorted hs c
      (Nat.le_of_lt_succ (mem_range.mp hk))),
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,
    sum_comm,arith_max_sum hs]
  simp_rw [arith_knot_count]
  rw [mul_add,mul_sum,add_assoc,← sum_add_distrib,mul_assoc]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem toricRoof_sum (s : I → ℝ) (c : ℝ) :
    2 * (∑ k ∈ range (Fintype.card I+1), toricRoof s c k) =
      2 * ((Fintype.card I:ℝ)+1) * c + (∑ i, ∑ j, max (s i) (s j)) + ∑ i, s i := by
  let e := (Fintype.equivFin I).symm
  let u := (Tuple.sort (s ∘ e)).trans e
  have hs : Monotone (s ∘ u) := Tuple.monotone_sort (s ∘ e)
  have he (k : ℕ) : toricRoof (s ∘ u) c k = toricRoof s c k := by
    unfold toricRoof toricWeight
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [u.sum_comp (fun i => max (s i) x)]
  have h := toricRoof_sum_sorted hs c
  simp_rw [he] at h
  have hm (i : I) : (∑ j, max (s i) (s (u j))) = ∑ j, max (s i) (s j) :=
    u.sum_comp (fun j => max (s i) (s j))
  simp only [Function.comp_apply,hm] at h
  rw [u.sum_comp (fun i => ∑ j, max (s i) (s j)),u.sum_comp s] at h
  exact h

end
end Bogomolov
