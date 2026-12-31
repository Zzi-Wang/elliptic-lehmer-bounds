import Bogomolov.ArithHilbertAsymptotic

/-! A Fekete argument with fixed padding and an error of smaller
order than the normalized volume. All sufficiently large integers
are reached by adding the remainder to the padding. -/
namespace Bogomolov
open Filter Topology
noncomputable section

theorem arith_div_ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun k : ℕ => ((k/d:ℕ):ℝ) / k) atTop (𝓝 (1/(d:ℝ))) := by
  have h₀ : Tendsto (fun k : ℕ => ((k%d:ℕ):ℝ) / k) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x := (d:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)
    · exact Eventually.of_forall fun _ => by positivity
    · exact Eventually.of_forall fun _ => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt _ hd).le) (Nat.cast_nonneg _)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).div_const (d:ℝ)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have he : (d:ℝ)*((k/d:ℕ):ℝ) + ((k%d:ℕ):ℝ) = k := by exact_mod_cast Nat.div_add_mod k d
  field_simp
  linarith

theorem arith_replicated_limit {u E : ℕ → ℝ} {C r : ℕ}
    (h : ∀ n > 0, ∀ m > 0, ∀ k ≥ m*C,
      (m:ℝ)^r*(u n-E n) ≤ u (m*n+k))
    (hu : ∀ n, 0 ≤ u n)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => u n / (n:ℝ)^r))
    (he : Tendsto (fun n : ℕ => E n / (n:ℝ)^r) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => u n / (n:ℝ)^r) atTop
      (𝓝 (limsup (fun n : ℕ => u n / (n:ℝ)^r) atTop)) := by
  let v (n : ℕ) := u n / (n:ℝ)^r
  have h₀ : ∀ᶠ n in atTop, 0 ≤ v n := Eventually.of_forall fun n => div_nonneg (hu n)
    (by positivity)
  have hl := isBoundedUnder_of_eventually_ge h₀
  obtain ⟨A,hA⟩ := hb
  change ∀ᶠ n in atTop, v n ≤ A at hA
  have h₁ := isCoboundedUnder_ge_of_eventually_le atTop hA
  have h₂ := isBoundedUnder_of_eventually_le hA
  let L := liminf v atTop
  have hlow (n : ℕ) (hn : 0 < n) :
      (1/((n+C:ℕ):ℝ))^r * (u n-E n) ≤ L := by
    have hd : 0 < n+C := by omega
    have ht := ((arith_div_ratio hd).pow r).mul_const (u n-E n)
    apply (le_liminf_iff h₁ hl).mpr
    intro x hx
    filter_upwards [eventually_ge_atTop (n+C),ht.eventually_const_lt hx] with k hk he'
    apply he'.trans_le
    let m := k/(n+C)
    have hm : 0 < m := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
    have hmk : m*n + m*C ≤ k := by
      rw [← Nat.mul_add]
      exact Nat.div_mul_le_self _ _
    have hu' := h n hn m hm (k-m*n) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hu'
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu' (by positivity)
  have hc : Tendsto (fun n : ℕ => (1 + (C:ℝ)/n)^r * L + E n / (n:ℝ)^r) atTop (𝓝 L) := by
    have ht := (tendsto_const_nhds (x := (C:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero,one_pow,one_mul] using
      (((ht.const_add 1).pow r).mul_const L).add he
  apply tendsto_of_le_liminf_of_limsup_le _ le_rfl h₂ hl
  change limsup v atTop ≤ L
  rw [← hc.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le atTop h₀)
    hc.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht := hlow n hn
  rw [one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)] at ht
  change u n / (n:ℝ)^r ≤ _
  rw [show (1+(C:ℝ)/n) = ((n+C:ℕ):ℝ) / n by
    rw [Nat.cast_add,add_div,div_self (by positivity)],div_pow,div_mul_eq_mul_div,
    ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end Bogomolov
