import Bogomolov.ArithPencilRank
import Bogomolov.ArithMeanDilation

/-! A projective linear series inside a function field has a generic
pencil whose restriction lowers its order by one. -/
namespace Bogomolov
open Module Filter IntermediateField
noncomputable section
variable {K L D : Type*} [Field K] [Field L] [Algebra K L]

def powerSize {R : Type*} [CommRing R] [Algebra K R] (V : Submodule K R) (n : ℕ) :=
  (finrank K ↥(V^n : Submodule K R):ℤ)

def PowerOrder (V : Submodule K L) (r : ℕ) : Prop :=
  ∃ d : ℤ, 0 < d ∧ ∀ᶠ n in atTop, diff r (powerSize V) n = d

theorem powerSize_zero_left (V : Submodule K L) (n : ℕ) :
    biSpaceRank (1:Submodule K L) V (0,n) = powerSize V n := by
  rw [biSpaceRank,biSpace,pow_zero,one_mul]
  rfl

theorem arith_unit_fg (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (1 : Submodule K L).FG := by rw [Submodule.one_eq_span];exact Submodule.fg_span_singleton _

variable {V : Submodule K L} {r : ℕ}

theorem PowerOrder.ne_bot (h : PowerOrder V r) : V ≠ ⊥ := by
  rintro rfl
  obtain ⟨d,hd,he⟩ := h
  have hz : ∀ᶠ n in atTop, 0 < powerSize (⊥ : Submodule K L) n :=
    arith_pos_descend (he.mono fun _ e => hd.trans_eq e.symm)
  obtain ⟨n,hn,h₁⟩ := (hz.and (eventually_gt_atTop 0)).exists
  have h' : (⊥ : Submodule K L)^n = ⊥ := zero_pow h₁.ne'
  rw [powerSize,h',finrank_bot,Nat.cast_zero] at hn
  omega

theorem PowerOrder.increasing (h : PowerOrder V (r+1)) :
    ∀ᶠ n in atTop, powerSize V n < powerSize V (n+1) := by
  obtain ⟨d,hd,he⟩ := h
  have h' : ∀ᶠ n in atTop, 0 < diff r (fwdDiff 1 (powerSize V)) n := by
    simp only [diff,Function.iterate_succ_apply] at he ⊢
    exact he.mono fun _ e => hd.trans_eq e.symm
  exact (arith_pos_descend h').mono fun _ h₁ => sub_pos.mp h₁

theorem PowerOrder.pencil [Infinite K] (h : PowerOrder V (r+1)) (hv : V.FG) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ N, x ≠ 0 ∧ PencilRegular 1 V x y N ∧ Transcendental K (y/x) := by
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp h.ne_bot
  obtain ⟨y,hy,N,hN⟩ := exists_regular_pencil (arith_unit_fg K L) hv hx
  obtain ⟨n,he,hn⟩ := (h.increasing.and (eventually_ge_atTop N)).exists
  refine ⟨x,hx,y,hy,N,hx',hN,?_⟩
  apply hN.transcendental (arith_unit_fg K L) hv hx hy hx' (m := 0) hn
  rw [powerSize_zero_left,powerSize_zero_left]
  exact he

theorem PowerOrder.restrict {x y : L} {N : ℕ} (h : PowerOrder V (r+1)) (hv : V.FG)
    (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (hp : PencilRegular 1 V x y N) (ht : Transcendental K (y/x)) :
    PowerOrder (restrictSeries K⟮y/x⟯ V) r := by
  let W := restrictSeries K⟮y/x⟯ V
  obtain ⟨d,hd,he⟩ := h
  have h₁ : (fun n => powerSize W (n+1)) =ᶠ[atTop] fwdDiff 1 (powerSize V) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h' := hp.rank_ratio (arith_unit_fg K L) hv hx hy hx' ht 0 hn
    rw [restrictSeries,scalarSpan_one,powerSize_zero_left,powerSize_zero_left,
      powerSize_zero_left] at h'
    exact h'
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((arith_diff_congr h₁ r).and he)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (M+1)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  obtain ⟨h₁,h₂⟩ := hM k (by omega)
  rw [diff_shift] at h₁
  rw [diff,Function.iterate_succ_apply] at h₂
  exact h₁.trans h₂

end
end Bogomolov
