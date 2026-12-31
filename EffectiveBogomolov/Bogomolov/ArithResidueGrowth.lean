import Bogomolov.ArithFilteredSlices

/-! Products of powers of the slices, at pairwise different orders
of vanishing, supply independent residual contributions. -/
namespace Bogomolov
open Module Finset
noncomputable section

theorem arith_block_sum {m : ℕ} (hm : 0 < m) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ range (n*m), f (i/m) (i%m)) = ∑ j ∈ range n, ∑ s ∈ range m, f j s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [Nat.mul_comm n m,Nat.mul_add_div hm,Nat.div_eq_of_lt (mem_range.mp hi),
        Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hi)]

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra K L]
    {M U A Z : Submodule K R} {e : R →ₐ[K] L} {g : R}

theorem arith_power_multiple {x : R} (h : ∀ z ∈ A, z*x ∈ M) (m : ℕ)
    {z : R} (hz : z ∈ A^m) : z*x^m ∈ M^m := by
  induction m generalizing z with
  | zero => simpa only [pow_zero,mul_one] using hz
  | succ m ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on (C := fun z => z*x^(m+1) ∈ M^(m+1)) hz ?_ ?_
    · intro a ha b hb
      rw [pow_succ,pow_succ,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih ha) (h b hb)
    · intro _ _ h₁ h₂
      rw [add_mul]
      exact Submodule.add_mem _ h₁ h₂

theorem arith_residue_product (M : Submodule K R) (hg : g ∈ U)
    (n j m : ℕ) {k s : ℕ} (hs : s ≤ k)
    {z : R} (hz : z ∈ (slices M U g n j)^m * U^(k-s)) :
    z*g^(m*j+s) ∈ M^m * U^k := by
  refine Submodule.mul_induction_on (C := fun z => z*g^(m*j+s) ∈ M^m * U^k) hz ?_ ?_
  · intro a ha b hb
    rw [pow_add,mul_mul_mul_comm,Nat.mul_comm m j,pow_mul]
    refine Submodule.mul_mem_mul
      (arith_power_multiple (fun _ ht => (slices_mem.mp ht).2) m ha) ?_
    have h' := Submodule.mul_mem_mul hb (U.pow_mem_pow hg s)
    rwa [← pow_add,Nat.sub_add_cancel hs] at h'
  · intro _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂

variable [IsDomain R]

theorem arith_residue_dimension (hg : g ≠ 0) (he : e g = 0) [Module.Finite K Z]
    (n : ℕ) (A : ℕ → Submodule K R)
    (h : ∀ i < n, ∀ z ∈ A i, z*g^i ∈ Z) :
    (∑ i ∈ range n, finrank K ((A i).map e.toLinearMap)) ≤ finrank K Z := by
  induction n generalizing Z A with
  | zero => simp
  | succ n ih =>
    let f := LinearMap.mulRight K g
    let W := Z.comap f
    have hi : Function.Injective f := fun _ _ h => mul_right_cancel₀ hg h
    have hl : W.map f ≤ Z ⊓ LinearMap.ker e.toLinearMap := by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      change e (x*g) = 0
      rw [map_mul,he,mul_zero]
    have h₁ : Module.Finite K W := Module.Finite.of_injective
      (LinearMap.codRestrict Z (f.comp W.subtype) (fun x => x.prop))
      (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
    have h₂ := Submodule.finiteDimensional_of_le
      (show Z ⊓ LinearMap.ker e.toLinearMap ≤ Z from inf_le_left)
    have h₃ := Submodule.finrank_mono hl
    rw [arith_map_rank_eq _ _ hi] at h₃
    have ht : A 0 ≤ Z := by
      intro x hx
      simpa using h 0 (Nat.succ_pos n) x hx
    have ha := ih (Z := W) (fun i => A (i+1)) (fun i hi z hz => by
      change z*g^i*g ∈ Z
      rw [mul_assoc,← pow_succ]
      exact h _ (Nat.succ_lt_succ hi) z hz)
    rw [sum_range_succ',add_comm]
    exact (Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono ht))
      (ha.trans h₃)).trans_eq (arith_map_rank e.toLinearMap Z)


theorem residue_power_lower (hU : U.FG) (hM : M.FG) (hg : g ≠ 0) (hg' : g ∈ U)
    (he : e g = 0) (n l : ℕ) {k m : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    (∑ j ∈ range l, ∑ s ∈ range m,
      finrank K ↥(((slices M U g n j).map e.toLinearMap)^m *
        (U.map e.toLinearMap)^(k-s) : Submodule K L)) ≤
      finrank K ↥(M^m*U^k : Submodule K R) := by
  have : Module.Finite K ↥(M^m*U^k : Submodule K R) :=
    Module.Finite.iff_fg.mpr ((hM.pow _).mul (hU.pow _))
  let A (i : ℕ) := (slices M U g n (i/m))^m * U^(k-i%m)
  have h (i : ℕ) (_ : i < l*m) (z : R) (hz : z ∈ A i) : z*g^i ∈ M^m*U^k := by
    have ht := arith_residue_product M hg' n (i/m) m
      (s := i%m) (k := k) ((Nat.mod_lt i hm).le.trans hk) hz
    rwa [Nat.div_add_mod] at ht
  have h' := arith_residue_dimension hg he (l*m) A h
  rw [← arith_block_sum hm]
  refine le_trans (le_of_eq ?_) h'
  exact sum_congr rfl fun _ _ => by
    unfold A
    rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]

end
end Bogomolov
