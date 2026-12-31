import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! A numerical polynomial is characterized by vanishing higher differences.
Its last nonzero difference gives the factorial-normalized leading coefficient. -/
open Filter Function
namespace Bogomolov
noncomputable section

def diff (k : ℕ) (f : ℕ → ℤ) := (fwdDiff (1 : ℕ))^[k] f
def Dies (f : ℕ → ℤ) (k : ℕ) : Prop := ∀ᶠ n in atTop, diff k f n = 0
def Numerical (f : ℕ → ℤ) : Prop := ∃ k, Dies f k

def dimOf (f : ℕ → ℤ) := sInf {k : ℕ | Dies f (k+1)}

open scoped Classical in
def degreeOf (f : ℕ → ℤ) : ℤ :=
  if h : ∃ c : ℤ, ∀ᶠ n in atTop, diff (dimOf f) f n = c then h.choose else 0

variable {f g : ℕ → ℤ} {k l : ℕ}

theorem diff_zero (f : ℕ → ℤ) : diff 0 f = f := rfl

theorem diff_succ (f : ℕ → ℤ) (k n : ℕ) :
    diff (k+1) f n = diff k f (n+1) - diff k f n := by
  unfold diff
  rw [iterate_succ_apply']
  rfl

theorem diff_shift (f : ℕ → ℤ) (k n d : ℕ) :
    diff k (fun i => f (i+d)) n = diff k f (n+d) :=
  fwdDiff_iter_comp_add 1 f d k n

theorem diff_sub (f g : ℕ → ℤ) (k n : ℕ) :
    diff k (fun i => f i - g i) n = diff k f n - diff k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [diff_succ, diff_succ, diff_succ, ih, ih]
    omega

theorem Dies.mono (h : Dies f k) (hl : k ≤ l) : Dies f l := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 ih
    exact eventually_atTop.2 ⟨N,fun n hn => by
      rw [diff_succ, hN (n+1) (by omega), hN n hn, sub_self]⟩

theorem Numerical.add (hf : Numerical f) (hg : Numerical g) :
    Numerical (fun n => f n + g n) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l, ?_⟩
  unfold Dies
  filter_upwards [hk.mono (le_max_left k l), hl.mono (le_max_right k l)] with n hn hm
  change diff (max k l) (f+g) n = 0
  unfold diff at *
  rw [fwdDiff_iter_add, Pi.add_apply, hn, hm, zero_add]

theorem numerical_shift (f : ℕ → ℤ) (d : ℕ) :
    Numerical (fun n => f (n+d)) ↔ Numerical f := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 hk
    refine ⟨k,eventually_atTop.2 ⟨N+d,fun n hn => ?_⟩⟩
    have h := hN (n-d) (by omega)
    rwa [diff_shift, Nat.sub_add_cancel (by omega)] at h
  · rintro ⟨k,hk⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 hk
    refine ⟨k,eventually_atTop.2 ⟨N,fun n hn => ?_⟩⟩
    rw [diff_shift]
    exact hN _ (by omega)

theorem numerical_of_difference (h : Numerical (fun n => f (n+1) - f n)) :
    Numerical f := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1, ?_⟩
  unfold Dies diff
  rw [iterate_succ_apply]
  exact hk

theorem Numerical.dies (h : Numerical f) : Dies f (dimOf f + 1) := by
  have hs : {k : ℕ | Dies f (k+1)}.Nonempty := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk.mono (by omega)⟩
  exact Nat.sInf_mem hs

theorem Numerical.degree (h : Numerical f) :
    ∀ᶠ n in atTop, diff (dimOf f) f n = degreeOf f := by
  have he : ∃ c : ℤ, ∀ᶠ n in atTop, diff (dimOf f) f n = c := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 h.dies
    refine ⟨diff (dimOf f) f N, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh := hN n hn
      rw [diff_succ, sub_eq_zero] at hh
      exact hh.trans ih
  unfold degreeOf
  rw [dite_eq_left he]
  exact he.choose_spec

private theorem neg_descend (h : ∀ᶠ n in atTop, f (n+1) - f n < 0) :
    ∀ᶠ n in atTop, f n < 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (n : ℕ) (hn : N ≤ n) : f n + n ≤ f N + N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hN n hn
      omega
  exact eventually_atTop.2 ⟨N + (f N).toNat + 1, fun n hn => by
    have := bound n (by omega)
    omega⟩

theorem diff_not_neg (f : ℕ → ℤ) (hf : ∀ n, 0 ≤ f n) (k : ℕ) :
    ¬ (∀ᶠ n in atTop, diff k f n < 0) := by
  induction k with
  | zero =>
    intro h
    obtain ⟨n,hn⟩ := h.exists
    exact (hf n).not_gt hn
  | succ k ih =>
    intro h
    apply ih
    apply neg_descend
    simpa only [diff_succ] using h

theorem Numerical.degree_pos (h : Numerical f) (hf : ∀ n, 0 < f n) :
    0 < degreeOf f := by
  rcases lt_trichotomy (degreeOf f) 0 with hneg | hz | hp
  · exfalso
    exact diff_not_neg f (fun n => (hf n).le) (dimOf f)
      (h.degree.mono fun _ he => he.trans_lt hneg)
  · have hd := h.degree
    rw [hz] at hd
    cases he : dimOf f with
    | zero =>
      rw [he,diff_zero] at hd
      obtain ⟨n,hn⟩ := hd.exists
      exact False.elim ((hf n).ne' hn)
    | succ k =>
      have hl : dimOf f ≤ k := Nat.sInf_le (s := {k : ℕ | Dies f (k+1)}) (by
        change Dies f (k+1)
        rw [← he]
        exact hd)
      omega
  · exact hp

theorem Numerical.dim_mono (hf : Numerical f) (hg : Numerical g)
    (hp : ∀ n, 0 < f n) (hle : ∀ n, f n ≤ g n) : dimOf f ≤ dimOf g := by
  by_contra! h
  have he := hg.dies.mono h
  have hd := hf.degree_pos hp
  apply diff_not_neg (fun n => g n - f n) (fun n => sub_nonneg.mpr (hle n)) (dimOf f)
  filter_upwards [he,hf.degree] with n hn hm
  rw [diff_sub,hn,hm]
  omega

theorem Numerical.dim_cut (hf : Numerical f) (hg : Numerical g)
    (hp : ∀ n, 0 < f n) (d : ℕ) (hle : ∀ n, g n + f (n+d) ≤ g (n+d)) :
    dimOf f < dimOf g := by
  by_contra! h
  have he : ∀ᶠ n in atTop, diff (dimOf f) g (n+d) = diff (dimOf f) g n := by
    have he' : ∃ c : ℤ, ∀ᶠ n in atTop, diff (dimOf f) g n = c := by
      rcases h.eq_or_lt with eq | lt
      · exact ⟨degreeOf g,eq ▸ hg.degree⟩
      · exact ⟨0,hg.dies.mono lt⟩
    obtain ⟨c,hc⟩ := he'
    obtain ⟨N,hN⟩ := eventually_atTop.1 hc
    exact eventually_atTop.2 ⟨N,fun n hn =>
      (hN (n+d) (by omega)).trans (hN n hn).symm⟩
  have hd := hf.degree_pos hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf.degree
  apply diff_not_neg (fun n => (g (n+d) - g n) - f (n+d))
    (fun n => by have := hle n; omega) (dimOf f)
  filter_upwards [he,eventually_ge_atTop N] with n hn hm
  rw [diff_sub,diff_sub,diff_shift,diff_shift,hn,hN (n+d) (by omega)]
  omega
end
end Bogomolov
