import Bogomolov.ArithLeading
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sampling a determinant sequence at multiples of a fixed positive
integer preserves its upper Hilbert mean when the numerators are monotone
and the denominators are eventually numerical polynomials. -/
namespace Bogomolov
open Filter
noncomputable section

theorem arith_pos_descend {f : ℕ → ℤ} {r : ℕ}
    (h : ∀ᶠ n in atTop, 0 < diff r f n) : ∀ᶠ n in atTop, 0 < f n := by
  induction r with
  | zero => exact h
  | succ r ih =>
    apply ih
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have h₁ (n : ℕ) (hn : N ≤ n) : diff r f N + n ≤ diff r f n + N := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn hi =>
        have h' := hN n hn
        rw [diff_succ] at h'
        omega
    filter_upwards [eventually_gt_atTop (N + (-diff r f N).toNat)] with n hn
    have := h₁ n (by omega)
    omega

theorem arith_shift_bound {f : ℕ → ℤ} {r : ℕ} {d : ℤ}
    (h : ∀ᶠ n in atTop, diff r f n = d) (hd : 0 < d) (L c : ℕ) :
    ∀ᶠ n in atTop, (L:ℤ)*f (n+c) ≤ (L+1:ℤ)*f n := by
  let g : ℕ → ℤ := fun n => (L+1:ℤ)*f n - (L:ℤ)*f (n+c)
  have hp : ∀ᶠ n in atTop, 0 < diff r g n := by
    filter_upwards [h,(tendsto_add_atTop_nat c).eventually h] with n hn hn'
    rw [show g = fun n => (L+1:ℤ)*f n - (L:ℤ)*f (n+c) from rfl, diff_sub,
      arith_diff_scale,arith_diff_scale,diff_shift,hn,hn']
    linarith
  exact (arith_pos_descend hp).mono fun _ hi => (sub_pos.mp hi).le

theorem arith_limsup_dilate {u : ℕ → ℝ} {g : ℕ → ℤ} {r : ℕ} {d : ℤ}
    (hn : ∀ n, 0 ≤ u n) (hb : IsBoundedUnder (· ≤ ·) atTop u)
    (hm : Monotone (fun n => u n * (g n : ℝ)))
    (hg : ∀ᶠ n in atTop, diff r g n = d) (hd : 0 < d)
    {q : ℕ} (hq : 0 < q) :
    limsup (fun n => u (n*q)) atTop = limsup u atTop := by
  have hp := arith_pos_descend (hg.mono fun _ h => hd.trans_eq h.symm)
  let v (n : ℕ) := u (n*q)
  have ht : Tendsto (fun n => n*q) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hq) tendsto_id
  have hu := isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
    (Eventually.of_forall hn)
  have hv := isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
    (Eventually.of_forall (show ∀ n, 0 ≤ v n from fun n => hn _))
  have hb' : IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨M,hM⟩ := hb
    refine ⟨M,?_⟩
    exact ht.eventually (show ∀ᶠ n in atTop, u n ≤ M from hM)
  refine le_antisymm ((limsup_le_iff hv hb').mpr fun _ hy =>
    ht.eventually (eventually_lt_of_limsup_lt hy hb)) ?_
  apply (limsup_le_iff hu hb).mpr
  intro y hy
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hz hb')
  have hz0 : 0 ≤ z := (hn _).trans (hN N le_rfl).le
  obtain ⟨L,hL⟩ := exists_nat_gt (z/(y-z))
  have hL0 : 0 < (L:ℝ) := (div_nonneg hz0 (sub_pos.mpr hzy).le).trans_lt hL
  have hL1 : z*((L:ℝ)+1) < (L:ℝ)*y := by
    have := (div_lt_iff₀ (sub_pos.mpr hzy)).mp hL
    linarith
  have hs := (eventually_all_finset (Finset.range (q+1))).mpr
    (fun c _ => arith_shift_bound hg hd L c)
  filter_upwards [hp,hs,eventually_ge_atTop (N*q)] with n hgn hsn hnN
  let m := n/q + 1
  let c := m*q - n
  have he : m*q = n/q*q + q := Nat.succ_mul _ _
  have hm1 : n ≤ m*q := by
    have := Nat.mod_add_div n q
    rw [Nat.mul_comm q (n/q)] at this
    have := Nat.mod_lt n hq
    omega
  have hc : c ≤ q := by
    have := Nat.div_mul_le_self n q
    omega
  have hc' : n+c = m*q := by omega
  have he' : (L:ℝ) * g (m*q) ≤ ((L:ℝ)+1) * g n := by
    have := hsn c (Finset.mem_range.mpr (by omega))
    rw [hc'] at this
    exact_mod_cast this
  have hmn : N ≤ m := (Nat.le_div_iff_mul_le hq |>.mpr hnN).trans (Nat.le_succ _)
  have hgn' : (0:ℝ) < g n := by exact_mod_cast hgn
  apply lt_of_mul_lt_mul_right _ hgn'.le
  apply lt_of_mul_lt_mul_left _ hL0.le
  calc
    _ ≤ (L:ℝ) * (u (m*q) * (g (m*q):ℝ)) := mul_le_mul_of_nonneg_left (hm hm1) hL0.le
    _ = u (m*q) * ((L:ℝ)*g (m*q)) := by ring
    _ ≤ u (m*q) * (((L:ℝ)+1)*g n) := mul_le_mul_of_nonneg_left he' (hn _)
    _ ≤ z * (((L:ℝ)+1)*g n) := mul_le_mul_of_nonneg_right (hN m hmn).le (by positivity)
    _ < (L:ℝ) * (y*g n) := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_lt_mul_of_pos_right hL1 hgn'

end
end Bogomolov
