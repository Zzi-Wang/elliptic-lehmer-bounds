import Bogomolov.ArithPencil

/-! Divisibility of the leading coefficient of a polynomial relation
in a regular pencil. The statement works over the initial coefficient
field without an algebraic closure hypothesis. -/
namespace Bogomolov
open Finset Module
noncomputable section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {U V : Submodule K R} {N m n : ℕ} {x y : R}

theorem biSpace_mul_pow {z : R} (hz : z ∈ biSpace U V (m,n)) (hy : y ∈ V) (k : ℕ) :
    z*y^k ∈ biSpace U V (m,n+k) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact biSpace_mul_right ih hy

theorem PencilRegular.iterate (h : PencilRegular U V x y N)
    (hy : y ∈ V) (hn : N ≤ n) {z : R} (hz : z ∈ biSpace U V (m,n+1))
    (k : ℕ) {w : R} (hw : w ∈ biSpace U V (m,n+k)) (he : z*y^k = w*x) :
    ∃ r ∈ biSpace U V (m,n), z = r*x := by
  induction k generalizing n z with
  | zero => exact ⟨w,hw,by simpa using he⟩
  | succ k ih =>
    rw [pow_succ',← mul_assoc] at he
    rw [show n+k.succ = n+1+k by omega] at hw
    obtain ⟨r,hr,hr'⟩ := ih (Nat.le_succ_of_le hn) (biSpace_mul_right hz hy) hw he
    exact h m n hn z hz r hr hr'

theorem PencilRegular.leading (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V)
    (hn : N ≤ n) (f : ℕ → R) (k : ℕ)
    (hf : ∀ i ≤ k, f i ∈ biSpace U V (m,n+1))
    (he : ∑ i ∈ range (k+1), f i * y^i * x^(k-i) = 0) :
    ∃ r ∈ biSpace U V (m,n), f k = r*x := by
  let w := ∑ i ∈ range k, -(f i * y^i * x^(k-i-1))
  have hw : w ∈ biSpace U V (m,n+k) := by
    refine Submodule.sum_mem _ fun i hi => Submodule.neg_mem _ ?_
    have h₁ := mem_range.mp hi
    have h₂ := biSpace_mul_pow (biSpace_mul_pow (hf i h₁.le) hy i) hx (k-i-1)
    rwa [show n+1+i+(k-i-1) = n+k by omega] at h₂
  refine h.iterate hy hn (hf k le_rfl) k hw ?_
  rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm,add_eq_zero_iff_eq_neg] at he
  rw [he,← sum_neg_distrib]
  unfold w
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [neg_mul,mul_assoc (f i * y^i),← pow_succ,Nat.sub_add_cancel (by omega)]

theorem PencilRegular.lead_eval (h : PencilRegular U V x y N) (hx : x ∈ V) (hy : y ∈ V)
    {t : R} (ht : t*x = y) (hn : N ≤ n) (f : ℕ → R) (k : ℕ)
    (hf : ∀ i ≤ k, f i ∈ biSpace U V (m,n+1))
    (he : ∑ i ∈ range (k+1), f i * t^i = 0) :
    ∃ r ∈ biSpace U V (m,n), f k = r*x := by
  apply h.leading hx hy hn f k hf
  have h₁ := congrArg (· * x^k) he
  rw [zero_mul,sum_mul] at h₁
  refine (sum_congr rfl (fun i hi => ?_)).trans h₁
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← ht,mul_pow,← mul_assoc,mul_assoc (f i * t^i),← pow_add,Nat.add_sub_of_le hi']

end
end Bogomolov
