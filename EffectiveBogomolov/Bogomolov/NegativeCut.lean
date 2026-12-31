import Bogomolov.NegativeRank
import Bogomolov.BinWindow

/-! Cutting in the second grading keeps the endpoint degree and
the adjacent mixed degree needed for the section bounds. -/
namespace Bogomolov
open Module IntermediateField Filter
noncomputable section

structure UpperPencil (H : Grid → ℤ) (r : ℕ) (b : ℤ) : Prop where
  order : GridOrder H (r+1)
  pos : 0 < b
  degree : mixedLead H 0 r = b
  mixed : ∀ d : ℕ, r = d+1 → mixedLead H 1 d ≤ b

variable {H G : Grid → ℤ} {r : ℕ} {b : ℤ}

theorem UpperPencil.restrict (h : UpperPencil H (r+1) b)
    (e : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H) : UpperPencil G r b where
  order := h.order.restrict e
  pos := h.pos
  degree := (mixedLead_restrict e 0 r).trans h.degree
  mixed d hd := by
    rw [mixedLead_restrict e,← hd]
    exact h.mixed r rfl

theorem UpperPencil.unbounded (h : UpperPencil H (r+1) b) :
    ∀ᶠ s : ℕ in atTop, ∀ z : ℤ, ∀ᶠ n : ℕ in atTop, z < H (s,n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.order.top (i := 0) (j := r+1) (zero_add _))
  filter_upwards [eventually_ge_atTop k.1] with s hs
  intro z
  apply diff_unbounded (d := r)
  filter_upwards [eventually_ge_atTop k.2] with n hn
  rw [gridRow_diff,hk (s,n) ⟨hs,hn⟩,h.degree]
  exact h.pos

theorem UpperPencil.linear_lt (h : UpperPencil H 1 b) :
    ∀ᶠ s : ℕ in atTop, ∀ m ≥ s, ∀ n > m, H (m,s) < H (s,n) := by
  obtain ⟨c,hc⟩ := h.order.linear
  obtain ⟨k,hk⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (max k.1 k.2)] with s hs
  intro m hm n hn
  rw [hk (m,s) ⟨by change k.1 ≤ m;omega,by change k.2 ≤ s;omega⟩,
      hk (s,n) ⟨by change k.1 ≤ s;omega,by change k.2 ≤ n;omega⟩,h.degree]
  simp only
  have h₁ := mul_le_mul_of_nonneg_right (h.mixed 0 rfl)
    (show (0:ℤ) ≤ (m:ℤ) - s by omega)
  have h₂ := mul_lt_mul_of_pos_left (show (m:ℤ) < n by omega) h.pos
  linarith

universe v
variable {K : Type*} {L : Type v} [Field K] [Infinite K] [Field L] [Algebra K L]
    {U V : Submodule K L}

theorem negativeRank_restrict (hu : U.FG) (hv : V.FG) (hu' : U ≠ ⊥) (hv' : V ≠ ⊥)
    (h : UpperPencil (biSpaceRank U V) (r+1) b) :
    ∃ t : L, UpperPencil (biSpaceRank (restrictSeries K⟮t⟯ U) (restrictSeries K⟮t⟯ V)) r b ∧
      ∀ᶠ s : ℕ in atTop, ∀ m n : ℕ,
        negativeRank U V s m n ≤ negativeRank U V s m (n+1) +
          negativeRank (restrictSeries K⟮t⟯ U) (restrictSeries K⟮t⟯ V) s m n := by
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hv'
  obtain ⟨y,hy,N,hp⟩ := exists_regular_pencil hu hv hx
  have ht : Transcendental K (y/x) := by
    obtain ⟨s,hs⟩ := h.unbounded.exists
    obtain ⟨n,hn,he⟩ := ((hs (biSpaceRank U V (s,N))).and (eventually_ge_atTop N)).exists
    by_contra h₀
    have le (i : ℕ) (hi : N ≤ i) : biSpaceRank U V (s,i) ≤ biSpaceRank U V (s,N) := by
      induction i,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        refine le_trans (le_of_not_gt fun hlt => ?_) ih
        exact h₀ (hp.transcendental hu hv hx hy hx' hi hlt)
    exact hn.not_ge (le n he)
  refine ⟨y/x,h.restrict ?_,?_⟩
  · filter_upwards [eventually_ge_atTop ((0,N):Grid)] with k hk
    exact hp.rank_ratio hu hv hx hy hx' ht k.1 hk.2
  · filter_upwards [eventually_gt_atTop N] with s hs
    exact fun m n => hp.negativeRank_cut hu hv hu' hv' hx hy hx' m s n hs

omit [Infinite K] in
theorem negativeRank_vanish (hu : U.FG) (hv : V.FG)
    (h : UpperPencil (biSpaceRank U V) (r+1) b) :
    ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, negativeRank U V s m n = 0 := by
  filter_upwards [h.unbounded] with s hs
  intro m
  filter_upwards [hs (biSpaceRank U V (m,s))] with n hn
  exact negativeRank_eq_zero hu hv hn

end
end Bogomolov

