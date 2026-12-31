import Bogomolov.ArithTranslatedSpace

/-! On a linear series of eventual growth d, a finite dimensional
subspace stable under ratios of sections has dimension defect at most
d. This argument does not require algebraic closure of the ground field. -/
namespace Bogomolov
open Filter Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {W V A B : Submodule K L} {d : ℕ} {x y : L}

def spaceSize (A : Submodule K L) := (finrank K A : ℤ)

def LinearGrowth (W V : Submodule K L) (d : ℕ) : Prop :=
  ∃ c : ℤ, ∀ᶠ n : ℕ in atTop, spaceSize (W * V^n) = d * n + c

theorem arith_bounded_slope {a b : ℕ} {c : ℤ}
    (h : ∀ᶠ n : ℕ in atTop, (a:ℤ)*n ≤ (b:ℤ)*n+c) : a ≤ b := by
  by_contra! hab
  obtain ⟨n,hn,hn'⟩ := (h.and (eventually_gt_atTop c.toNat)).exists
  have he : (b:ℤ)+1 ≤ a := by exact_mod_cast hab
  have h₁ := mul_le_mul_of_nonneg_right he (Int.natCast_nonneg n)
  have h₂ : c < (n:ℤ) := by omega
  linarith

theorem LinearGrowth.unbounded (h : LinearGrowth W V d) (hd : 0 < d) (n M : ℕ) :
    ∃ k : ℕ, M < finrank K ↥(W * V^(n+k) : Submodule K L) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨k,hk,hk'⟩ := (((tendsto_atTop_mono (fun k : ℕ => Nat.le_add_left k n)
    tendsto_id).eventually hc).and (eventually_gt_atTop (M+(-c).toNat))).exists
  refine ⟨k,?_⟩
  have he : ((n+k:ℕ):ℤ) ≤ (d:ℤ)*(n+k:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left (n+k) hd
  unfold spaceSize at hk
  omega

theorem arith_grow_recurrence {k : ℕ}
    (h : A * V^(k+1) = translatedSpace x (A * V^k)) (m : ℕ) :
    A * V^(k+m) = translatedSpace (x^m) (A * V^k) := by
  induction m with
  | zero =>
    rw [pow_zero,Nat.add_zero]
    have hi : LinearMap.mulLeft K (1:L) = LinearMap.id := by ext;simp
    rw [translatedSpace,hi,Submodule.map_id]
  | succ m ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc,ih,translated_mul,mul_assoc,← pow_succ,
      h,translated_comp,pow_succ]

theorem LinearGrowth.strict (h : LinearGrowth W V d) (hd : 0 < d)
    (hw : W.FG) (hv : V.FG) (ha : A.FG) (hn : A ≠ ⊥)
    (hx : x ∈ V) (hx' : x ≠ 0) (k : ℕ) :
    translatedSpace x (A*V^k) < A*V^(k+1) := by
  have hl : translatedSpace x (A*V^k) ≤ A*V^(k+1) := by
    rw [pow_succ,← mul_assoc]
    exact translated_subset_mul _ hx
  apply lt_of_le_of_ne hl
  intro he
  obtain ⟨a,ha',ha₀⟩ := A.ne_bot_iff.mp hn
  let Z := (A*V^k)*W
  have : Module.Finite K Z := Module.Finite.iff_fg.mpr ((ha.mul (hv.pow k)).mul hw)
  obtain ⟨m,hm⟩ := h.unbounded hd k (finrank K Z)
  have h₁ : translatedSpace a (W * V^(k+m)) ≤ translatedSpace (x^m) Z := by
    unfold Z
    rw [← translated_mul _ W (x^m),← arith_grow_recurrence he.symm m,mul_comm (A * _) W,
      mul_comm A,← mul_assoc]
    exact translated_subset_mul _ ha'
  have := translated_finite (A := Z) (x^m)
  have h₂ := Submodule.finrank_mono h₁
  rw [translated_rank _ ha₀,translated_rank _ (pow_ne_zero m hx')] at h₂
  exact hm.not_ge h₂

theorem translated_stable_mul (h : A*B ≤ translatedSpace y A) (C : Submodule K L) :
    (A*C)*B ≤ translatedSpace y (A*C) := by
  rw [← translated_mul,mul_right_comm]
  exact Submodule.mul_le.mpr fun _ ht _ hc => Submodule.mul_mem_mul (h ht) hc

theorem translated_stable_times (h : A*B ≤ translatedSpace y A) (x : L) :
    translatedSpace x A * B ≤ translatedSpace y (translatedSpace x A) := by
  rw [translated_mul,translated_comm _ y]
  exact translated_le h x


theorem LinearGrowth.stabilizer (h : LinearGrowth W V d) (hd : 0 < d)
    (hw : W.FG) (hv : V.FG) (hV : V ≠ ⊥)
    (ha : A.FG) (hna : A ≠ ⊥) {n : ℕ} (hA : A ≤ W*V^n)
    (hy : y ≠ 0) (hstable : A*B ≤ translatedSpace y A) :
    finrank K B ≤ d := by
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hV
  have hl (m : ℕ) : m * finrank K B ≤ finrank K ↥(A * V^m : Submodule K L) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have : Module.Finite K ↥(A * V^m : Submodule K L) :=
        Module.Finite.iff_fg.mpr (ha.mul (hv.pow _))
      have : Module.Finite K ↥(A * V^(m+1) : Submodule K L) :=
        Module.Finite.iff_fg.mpr (ha.mul (hv.pow _))
      have := translated_finite (A := A*V^m) x
      have hr := translated_rank_increase
        (translated_stable_times (translated_stable_mul hstable (V^m)) x)
        (translated_stable_mul hstable (V^(m+1))) hy (h.strict hd hw hv ha hna hx hx' m)
      rw [translated_rank _ hx'] at hr
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans hr
  obtain ⟨c,hc⟩ := h
  apply arith_bounded_slope (c := d*(n:ℤ)+c)
  have ht : Tendsto (fun m : ℕ => n+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  filter_upwards [ht.eventually hc] with m hm
  have : Module.Finite K ↥(W * V^(n+m) : Submodule K L) :=
    Module.Finite.iff_fg.mpr (hw.mul (hv.pow _))
  have ha' : A*V^m ≤ W*V^(n+m) := by
    rw [pow_add,← mul_assoc]
    exact Submodule.mul_le.mpr fun _ hu _ hv => Submodule.mul_mem_mul (hA hu) hv
  have h₀ := Int.ofNat_le.mpr ((hl m).trans (Submodule.finrank_mono ha'))
  unfold spaceSize at hm
  push_cast at h₀ hm
  linarith

end
end Bogomolov
