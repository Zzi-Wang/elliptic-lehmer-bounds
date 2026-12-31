import Bogomolov.NegativeInduction

/-! For two systems with the same endpoint and adjacent degrees,
a positive excess in the first degree supplies a nonzero multiplier. -/
namespace Bogomolov
open Module Filter
noncomputable section

theorem binomial_top_difference (d n : ℕ) :
    diff d (fun i => (i.choose d : ℤ)) n = 1 := by
  induction d with
  | zero => simp [diff_zero]
  | succ d ih =>
    let f : ℕ → ℤ := fun i => i.choose (d+1)
    have he : (fun i => f (i+1) - f i) = (fun i : ℕ => (i.choose d:ℤ)) := by
      funext i
      simp [f,Nat.choose_succ_succ]
    rw [← he,diff_sub,diff_shift] at ih
    rw [diff_succ]
    exact ih

theorem positive_binomial_remainder {g : ℕ → ℤ} {d : ℕ} {a b : ℤ}
    (h : ∀ᶠ i in atTop, diff d g i = a) (hp : 0 < b) (hle : b ≤ a) (s k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 <
      g ((k+1)*n) - b * binWindow d ((k+1)*n+s) 0 + b * binWindow d ((k+1)*n+s) (k*n) := by
  let B : ℕ → ℤ := fun i => i.choose d
  have hb : ∀ᶠ i in atTop, diff d B i = 1 := Eventually.of_forall (binomial_top_difference d)
  have h₁ := arith_diff_dilate h (k+1) (Nat.succ_pos _) 0
  have h₂ := arith_diff_dilate hb (k+1) (Nat.succ_pos _) (s+d)
  have h₃ := arith_diff_dilate hb 1 Nat.one_pos (s+d)
  simp only [Nat.add_zero] at h₁
  simp only [one_mul,Nat.cast_one,one_pow] at h₃
  have aux : ∀ᶠ n : ℕ in atTop, 0 <
      g ((k+1)*n) - b * B ((k+1)*n+(s+d)) + b * B (n+(s+d)) := by
    apply top_diff_pos (d := d)
    filter_upwards [h₁,h₂,h₃] with n hg ht hu
    rw [arith_diff_add,diff_sub,arith_diff_scale,arith_diff_scale,hg,ht,hu]
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ ((↑(k+1:ℕ)):ℤ)^d by positivity)
    linarith
  filter_upwards [aux] with n hn
  have he : (k+1)*n+s-k*n = n+s := by rw [Nat.succ_mul];omega
  have hl : k*n ≤ (k+1)*n+s := by rw [Nat.succ_mul];omega
  simpa only [binWindow,ite_eq_left (Nat.zero_le _),ite_eq_left hl,Nat.sub_zero,
    he,Nat.add_assoc,B] using hn

variable {K L : Type*} [Field K] [Infinite K] [Field L] [Algebra K L]
    {U V : Submodule K L} {r : ℕ} {b : ℤ}

theorem negativeRank_positive (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥)
    (h : UpperPencil (biSpaceRank U V) (r+1) b)
    (he : b ≤ mixedLead (biSpaceRank U V) (r+1) 0) :
    ∀ᶠ s : ℕ in atTop, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      0 < negativeRank U V s ((k+1)*n+s) (k*n) := by
  obtain ⟨p,hp⟩ := eventually_atTop.mp (h.order.top (i := r+1) (j := 0) rfl)
  filter_upwards [eventually_ge_atTop p.2,negativeRank_sharp hu hv hu' hv' h] with s hs hm
  intro k
  have hg : ∀ᶠ n in atTop, diff (r+1) (fun m => biSpaceRank U V (m,s)) n =
      mixedLead (biSpaceRank U V) (r+1) 0 := by
    filter_upwards [eventually_ge_atTop p.1] with n hn
    rw [gridColumn_diff]
    exact hp _ ⟨hn,hs⟩
  filter_upwards [positive_binomial_remainder hg h.pos he s k] with n hn
  exact hn.trans_le (hm _ _)

theorem series_multiplier (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥)
    (h : UpperPencil (biSpaceRank U V) (r+1) b)
    (he : b ≤ mixedLead (biSpaceRank U V) (r+1) 0) :
    ∀ᶠ s : ℕ in atTop, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ a : L, a ≠ 0 ∧
      ∀ z ∈ biSpace U V (s,k*n), a*z ∈ biSpace U V ((k+1)*n+s,s) := by
  filter_upwards [negativeRank_positive hu hv hu' hv' h he] with s hs
  intro k
  filter_upwards [hs k] with n hn
  unfold negativeRank at hn
  have hne : seriesColon (biSpace U V ((k+1)*n+s,s)) (biSpace U V (s,k*n)) ≠ ⊥ := by
    intro hz
    rw [hz,finrank_bot,Nat.cast_zero] at hn
    exact lt_irrefl _ hn
  obtain ⟨a,ha,ha'⟩ := (seriesColon _ _).ne_bot_iff.mp hne
  exact ⟨a,ha',ha⟩

end
end Bogomolov

