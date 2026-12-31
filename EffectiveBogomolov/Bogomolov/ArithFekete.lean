import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An almost superadditive limit theorem for the losses that arise
from interpolation and from the constant term of a curve Hilbert
polynomial. Balanced splitting keeps the total logarithmic loss linear
in the number of blocks. -/
namespace Bogomolov
open Filter Topology Real
noncomputable section

def logarithmicLoss (C : ℝ) (n : ℕ) := C + 2 * log n

def splittingLoss (C : ℝ) (n : ℕ) := logarithmicLoss C n + 4 * log 3

theorem logarithmicLoss_step (C : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m ≤ 3*n) : logarithmicLoss C m ≤ logarithmicLoss C n + 2 * log 3 := by
  have h₁ := log_le_log (Nat.cast_pos.mpr hm) (show (m:ℝ) ≤ 3*n by exact_mod_cast h)
  rw [log_mul (by norm_num) (by positivity)] at h₁
  unfold logarithmicLoss
  linarith

theorem splittingLoss_div (C : ℝ) :
    Tendsto (fun n : ℕ => splittingLoss C n / n) atTop (𝓝 0) := by
  have hn : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have h₁ := (tendsto_const_nhds (x := C)).div_atTop hn
  have h₂ := (tendsto_const_nhds (x := 4*log 3)).div_atTop hn
  simpa only [splittingLoss,logarithmicLoss,add_div,mul_div_assoc,mul_zero,zero_add] using
    (h₁.add (h.const_mul 2)).add h₂

variable {u : ℕ → ℝ} {C : ℝ} {N : ℕ}

theorem arith_multiple_lower
    (h : ∀ p ≥ N, ∀ q ≥ N, u p + u q - logarithmicLoss C (p+q) ≤ u (p+q))
    {d : ℕ} (hd : N ≤ d) (hd₀ : 0 < d) (k : ℕ) (hk : 0 < k) :
    k * (u d - splittingLoss C d) + splittingLoss C (k*d) ≤ u (k*d) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h₁ : k = 1
    · rw [h₁,one_mul,Nat.cast_one,one_mul,sub_add_cancel]
    let a := k/2
    let b := k-a
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have he : k = a+b := by omega
    have h₁ := ih a (by omega) ha
    have h₂ := ih b (by omega) hb
    have h₃ := h (a*d) (hd.trans (Nat.le_mul_of_pos_left d ha)) (b*d)
      (hd.trans (Nat.le_mul_of_pos_left d hb))
    have h₄ := logarithmicLoss_step C (Nat.mul_pos hk hd₀) (Nat.mul_pos ha hd₀)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right d (by omega))
    have h₅ := logarithmicLoss_step C (Nat.mul_pos hk hd₀) (Nat.mul_pos hb hd₀)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right d (by omega))
    rw [← Nat.add_mul,← he] at h₃
    have he' : (k:ℝ) = (a:ℝ)+b := by exact_mod_cast he
    rw [he']
    unfold splittingLoss at h₁ h₂ ⊢
    linarith

theorem arith_block_exists {n d : ℕ} (hd : 0 < d) (h : 2*d ≤ n) :
    ∃ k r, 0 < k ∧ d ≤ r ∧ r ≤ 2*d ∧ n = k*d + r := by
  have hk := (Nat.le_div_iff_mul_le hd).mpr h
  refine ⟨n/d-1,n%d+d,by omega,by omega,by have := Nat.mod_lt n hd;omega,?_⟩
  have he := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n/d)] at he
  rw [Nat.sub_mul,Nat.one_mul]
  have h' := Nat.mul_le_mul_right d hk
  omega


theorem arith_block_lower
    (h : ∀ p ≥ N, ∀ q ≥ N, u p + u q - logarithmicLoss C (p+q) ≤ u (p+q))
    (hu : ∀ n, 0 ≤ u n) {d : ℕ} (hd : N ≤ d) (hd₀ : 0 < d)
    {n : ℕ} (hn : 2*d ≤ n) :
    let L := (u d - splittingLoss C d) / d
    L - 2*d*|L|/n ≤ u n/n := by
  intro L
  have hn₀ : 0 < n := by omega
  obtain ⟨k,r,hk,hr,hr',he⟩ := arith_block_exists hd₀ hn
  have hk' := Nat.le_mul_of_pos_left d hk
  have h₁ := arith_multiple_lower h hd hd₀ k hk
  have h₂ := h (k*d) (hd.trans hk') r (hd.trans hr)
  rw [← he] at h₂
  have h₃ := logarithmicLoss_step C hn₀ (Nat.mul_pos hk hd₀) (by omega)
  have h₄ : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  have h₅ : L * d = u d - splittingLoss C d := div_mul_cancel₀ _ (by positivity)
  have h₆ : L * r ≤ 2*d*|L| := by
    rw [mul_comm L]
    exact (mul_le_mul_of_nonneg_left (le_abs_self L) (Nat.cast_nonneg r)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr') (abs_nonneg L))
  have h₇ : (k:ℝ) * (u d - splittingLoss C d) ≤ u n := by
    unfold splittingLoss at h₁ ⊢
    linarith [hu r]
  rw [← h₅] at h₇
  have he' : (n:ℝ) = k*(d:ℝ)+r := by exact_mod_cast he
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),sub_mul,div_mul_cancel₀ _ (by positivity),he']
  linarith

theorem arith_almost_superadditive
    (h : ∀ p ≥ N, ∀ q ≥ N, u p + u q - logarithmicLoss C (p+q) ≤ u (p+q))
    (hu : ∀ n, 0 ≤ u n) {B : ℝ} (hb : ∀ n, u n ≤ n*B) :
    Tendsto (fun n : ℕ => u n/n) atTop (𝓝 (limsup (fun n : ℕ => u n/n) atTop)) := by
  let v (n : ℕ) := u n / n
  have hv : ∀ᶠ n in atTop, 0 ≤ v n :=
    Eventually.of_forall fun n => div_nonneg (hu n) (Nat.cast_nonneg _)
  have hw : ∀ᶠ n in atTop, v n ≤ B := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr ((hb n).trans_eq (mul_comm ..))
  have hu₁ := isBoundedUnder_of_eventually_le hw
  have hu₂ := isBoundedUnder_of_eventually_ge hv
  have hc₁ := isCoboundedUnder_le_of_eventually_le atTop hv
  have hc₂ := isCoboundedUnder_ge_of_eventually_le atTop hw
  have hlim (d : ℕ) (hd : N ≤ d) (hd₀ : 0 < d) :
      v d - splittingLoss C d / d ≤ liminf v atTop := by
    rw [show v d = u d / d from rfl,← sub_div]
    let L := (u d - splittingLoss C d) / d
    have ht : Tendsto (fun n : ℕ => L - 2*d*|L|/n) atTop (𝓝 L) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := L)).sub
        ((tendsto_const_nhds (x := 2*d*|L|)).div_atTop tendsto_natCast_atTop_atTop)
    apply (le_liminf_iff hc₂ hu₂).mpr
    intro x hx
    filter_upwards [eventually_ge_atTop (2*d),ht.eventually_const_lt hx] with n hn he
    exact he.trans_le (arith_block_lower h hu hd hd₀ hn)
  apply tendsto_of_le_liminf_of_limsup_le _ le_rfl hu₁ hu₂
  apply (limsup_le_iff hc₁ hu₁).mpr
  intro y hy
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    (splittingLoss_div C).eventually_lt_const (sub_pos.mpr hy)] with d hd hd₀ he
  linarith [hlim d hd hd₀]

end
end Bogomolov
