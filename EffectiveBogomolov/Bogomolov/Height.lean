import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Tate's limiting construction on a commutative group. We work with a
logarithmic height and the symmetric polarization normalization. -/
open Filter Topology
namespace Bogomolov
noncomputable section
variable {A : Type*} [AddCommGroup A]

def ApproxQuad (h : A → ℝ) (C : ℝ) : Prop :=
  ∀ x y : A, |h (x+y) + h (x-y) - 2*(h x + h y)| ≤ C

def iterateHeight (h : A → ℝ) (x : A) (n : ℕ) : ℝ :=
  (1/4:ℝ)^n * h ((2^n : ℕ) • x)

def tate (h : A → ℝ) (x : A) : ℝ := limUnder atTop (iterateHeight h x)

variable {h : A → ℝ} {C : ℝ}

theorem step_bound (H : ApproxQuad h C) (x : A) (n : ℕ) :
    dist (iterateHeight h x n) (iterateHeight h x (n+1)) ≤
      ((C+|h 0|)/4) * (1/4)^n := by
  let y := (2^n : ℕ) • x
  have b := H y y
  rw [sub_self] at b
  have hsub : |4*h y - h (y+y)| ≤ C+|h 0| := by
    rw [abs_le] at b ⊢
    constructor <;> linarith [le_abs_self (h 0), neg_le_abs (h 0)]
  have hd : (2^(n+1) : ℕ) • x = y+y := by
    rw [pow_succ',mul_smul,two_smul]
  have he : iterateHeight h x n - iterateHeight h x (n+1) =
      ((1/4:ℝ)^n/4)*(4*h y - h (y+y)) := by
    unfold iterateHeight
    rw [hd, pow_succ]
    change (1/4:ℝ)^n * h y - _ = _
    ring
  rw [Real.dist_eq, he, abs_mul, abs_of_pos (by positivity : 0 < (1/4:ℝ)^n/4)]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (le_of_eq (by ring))

theorem tate_limit (H : ApproxQuad h C) (x : A) :
    Tendsto (iterateHeight h x) atTop (𝓝 (tate h x)) :=
  (cauchySeq_of_le_geometric _ _ (by norm_num : (1/4:ℝ) < 1) (step_bound H x)).tendsto_limUnder

theorem tate_error (H : ApproxQuad h C) (x : A) (n : ℕ) :
    |iterateHeight h x n - tate h x| ≤ ((C+|h 0|)/3) * (1/4)^n := by
  have b := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/4:ℝ) < 1)
    (step_bound H x) (tate_limit H x) n
  rw [Real.dist_eq] at b
  exact b.trans (le_of_eq (by ring))

theorem tate_nonnegative (H : ApproxQuad h C) (hp : ∀ y, 0 ≤ h y) (x : A) :
    0 ≤ tate h x :=
  ge_of_tendsto (tate_limit H x) (Eventually.of_forall fun _ =>
    mul_nonneg (by positivity) (hp _))

theorem tate_parallelogram (H : ApproxQuad h C) (x y : A) :
    tate h (x+y) + tate h (x-y) = 2 * (tate h x + tate h y) := by
  have ht := ((tate_limit H (x+y)).add (tate_limit H (x-y))).sub
    (((tate_limit H x).add (tate_limit H y)).const_mul 2)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (squeeze_zero_norm (a := fun n : ℕ => (1/4:ℝ)^n * C) ?_ ?_)
  · intro n
    simp only [Real.norm_eq_abs, iterateHeight, nsmul_add, nsmul_sub]
    have b := mul_le_mul_of_nonneg_left (H ((2^n:ℕ) • x) ((2^n:ℕ) • y))
      (show 0 ≤ (1/4:ℝ)^n by positivity)
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^n), ← abs_mul] at b
    simp only [abs_of_pos (by positivity : 0 < (1/4:ℝ)^n)] at b
    exact le_trans (le_of_eq (congrArg abs (by ring))) b
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const C

theorem tate_zero (H : ApproxQuad h C) : tate h 0 = 0 := by
  have b := tate_parallelogram H 0 0
  simp only [add_zero, sub_self] at b
  linarith

theorem tate_nsmul (H : ApproxQuad h C) (x : A) (n : ℕ) :
    tate h (n • x) = (n:ℝ)^2 * tate h x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tate_zero H]
  | one => simp
  | more n h0 h1 =>
    have b := tate_parallelogram H ((n+1) • x) x
    rw [← succ_nsmul, show (n+1) • x - x = n • x by rw [succ_nsmul, add_sub_cancel_right],
        h0, h1] at b
    push_cast at *
    linarith
end
end Bogomolov
