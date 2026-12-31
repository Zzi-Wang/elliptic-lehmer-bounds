import Bogomolov.Differences
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Finite

/-! Leading finite differences of products and substitutions. -/
namespace Bogomolov
open Filter Function
noncomputable section
variable {f g : ℕ → ℤ} {a b : ℤ} {r s : ℕ}

theorem arith_diff_congr (he : f =ᶠ[atTop] g) (k : ℕ) :
    diff k f =ᶠ[atTop] diff k g := by
  induction k with
  | zero => exact he
  | succ k ih =>
    filter_upwards [ih, (tendsto_add_atTop_nat 1).eventually ih] with n h h'
    rw [diff_succ,diff_succ,h,h']

theorem arith_diff_add (f g : ℕ → ℤ) (k n : ℕ) :
    diff k (fun n => f n + g n) n = diff k f n + diff k g n := by
  change diff k (f+g) n = _
  rw [diff,fwdDiff_iter_add]
  rfl

theorem arith_diff_scale (f : ℕ → ℤ) (a : ℤ) (k n : ℕ) :
    diff k (fun n => a * f n) n = a * diff k f n := by
  change diff k (a • f) n = _
  rw [diff,fwdDiff_iter_const_smul]
  rfl

theorem arith_diff_product (hf : ∀ᶠ n in atTop, diff r f n = a)
    (hg : ∀ᶠ n in atTop, diff s g n = b) :
    ∀ᶠ n in atTop, diff (r+s) (fun n => f n * g n) n =
      ((r+s).choose r:ℤ) * a * b := by
  induction r generalizing f s g with
  | zero =>
    have he : (fun n => f n*g n) =ᶠ[atTop] (fun n => a*g n) := by
      filter_upwards [hf] with n hn
      rw [diff_zero] at hn
      simp only [hn]
    filter_upwards [arith_diff_congr he s,hg] with n hn hm
    simp only [Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,hn,arith_diff_scale,hm]
  | succ r ih =>
    induction s generalizing g with
    | zero =>
      have he : (fun n => f n*g n) =ᶠ[atTop] (fun n => b*f n) := by
        filter_upwards [hg] with n hn
        rw [diff_zero] at hn
        simp only [hn,mul_comm]
      filter_upwards [arith_diff_congr he (r+1),hf] with n hn hm
      simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,one_mul,hn,arith_diff_scale,hm]
      rw [mul_comm]
    | succ s ig =>
      have hf' : ∀ᶠ n in atTop, diff r (fwdDiff 1 f) n = a := by
        simpa only [diff,iterate_succ_apply] using hf
      have hg' : ∀ᶠ n in atTop, diff s (fwdDiff 1 g) n = b := by
        simpa only [diff,iterate_succ_apply] using hg
      have hg₁ : ∀ᶠ n in atTop, diff (s+1) (fun n => g (n+1)) n = b := by
        simp_rw [diff_shift]
        exact (tendsto_add_atTop_nat 1).eventually hg
      have e : fwdDiff 1 (fun n => f n*g n) =
          (fun n => fwdDiff 1 f n * g (n+1) + f n * fwdDiff 1 g n) := by
        funext n
        unfold fwdDiff
        ring
      filter_upwards [ih hf' hg₁,ig hg'] with n hn hm
      rw [show r.succ+s.succ = (r.succ+s).succ from rfl,
        show diff (r.succ+s).succ (fun n => f n*g n) =
          diff (r.succ+s) (fwdDiff 1 (fun n => f n*g n)) from iterate_succ_apply _ _ _,
        e,arith_diff_add,hm]
      rw [show r+(s+1) = r.succ+s by omega] at hn
      rw [hn,Nat.choose_succ_succ,Nat.cast_add]
      ring

theorem arith_diff_dilate (hf : ∀ᶠ n in atTop, diff r f n = a)
    (q : ℕ) (hq : 0 < q) (c : ℕ) :
    ∀ᶠ n in atTop, diff r (fun n => f (q*n+c)) n = (q:ℤ)^r * a := by
  induction r generalizing f c with
  | zero =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp hf
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : n ≤ q*n := Nat.le_mul_of_pos_left n hq
    simp only [diff_zero,pow_zero,one_mul] at hN ⊢
    exact hN _ (by omega)
  | succ r ih =>
    have hf' : ∀ᶠ n in atTop, diff r (fwdDiff 1 f) n = a := by
      simpa only [diff,iterate_succ_apply] using hf
    let F := fun i n => fwdDiff 1 f (q*n+(c+i))
    have hF : ∀ᶠ n in atTop, ∀ i ∈ Finset.range q, diff r (F i) n = (q:ℤ)^r * a :=
      (eventually_all_finset _).mpr (fun i _ => ih hf' _)
    have he : fwdDiff 1 (fun n => f (q*n+c)) = ∑ i ∈ Finset.range q, F i := by
      funext n
      rw [Finset.sum_apply]
      have h := Finset.sum_range_sub (fun i => f (q*n+(c+i))) q
      simp only [F,fwdDiff,Nat.mul_succ]
      rw [show q*n+q+c = q*n+(c+q) by omega]
      simpa [Nat.add_assoc] using h.symm
    filter_upwards [hF] with n hn
    unfold diff at hn ⊢
    rw [iterate_succ_apply,he,fwdDiff_iter_finsetSum,Finset.sum_apply,
      Finset.sum_congr rfl hn,Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ']
    ring

theorem arith_leading_unique (hf : ∀ᶠ n in atTop, diff r f n = a) (ha : a ≠ 0) :
    dimOf f = r ∧ degreeOf f = a := by
  have h : Dies f (r+1) := by
    unfold Dies
    filter_upwards [hf,(tendsto_add_atTop_nat 1).eventually hf] with n hn hm
    rw [diff_succ,hn,hm,sub_self]
  have hd : dimOf f ≤ r := Nat.sInf_le (s := {n : ℕ | Dies f (n+1)}) h
  have hn : Numerical f := ⟨r+1,h⟩
  have he : dimOf f = r := by
    apply le_antisymm hd
    by_contra! hl
    obtain ⟨_,h₁,h₂⟩ := (hf.and (hn.dies.mono hl)).exists
    exact ha (h₁.symm.trans h₂)
  have hh := hn.degree
  rw [he] at hh
  obtain ⟨_,h₁,h₂⟩ := (hf.and hh).exists
  exact ⟨he,h₂.symm.trans h₁⟩

end
end Bogomolov
