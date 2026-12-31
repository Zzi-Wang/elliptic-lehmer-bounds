import Bogomolov.ArithGenericBlock
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! A fixed common denominator embeds the ambient graded module
into a shifted free block. -/
namespace Bogomolov
open Module Finset
noncomputable section

variable {K R T : Type*} [Field K] [CommRing R] [Algebra K R]

def MultiplicativeSeries (V : Submodule K R) : Prop :=
  ∀ n m : ℕ, ∀ x ∈ V^n, ∀ y ∈ V^m, x ≠ 0 → y ≠ 0 → x*y ≠ 0

variable {U V : Submodule K R} {w : T → R} {s : Finset T} {d N : ℕ}

theorem MultiplicativeSeries.of_le (h : MultiplicativeSeries V) (hu : U ≤ V^d) :
    MultiplicativeSeries U := by
  intro n m x hx y hy
  have h₁ := pow_le_pow_left hu n
  have h₂ := pow_le_pow_left hu m
  rw [← pow_mul] at h₁ h₂
  exact h _ _ _ (h₁ hx) _ (h₂ hy)

theorem arith_block_denominator [Nontrivial R] (hu : MultiplicativeSeries U)
    (h : ∀ i, ∃ n, ∃ z ∈ U^n, z ≠ 0 ∧ w i*z ∈ multiplierSpace w s * U^n)
    (t : Finset T) :
    ∃ k, ∃ z ∈ U^k, z ≠ 0 ∧ ∀ i ∈ t, w i*z ∈ multiplierSpace w s * U^k := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0,1,by rw [pow_zero,← Submodule.one_le],one_ne_zero,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i t _ ih =>
    obtain ⟨m,x,hx,hx',h₁⟩ := h i
    obtain ⟨n,y,hy,hy',h₂⟩ := ih
    refine ⟨m+n,x*y,by rw [pow_add];exact Submodule.mul_mem_mul hx hy,
      hu _ _ _ hx _ hy hx' hy',fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · rw [pow_add,← mul_assoc,← mul_assoc]
      exact Submodule.mul_mem_mul h₁ hy
    · rw [Nat.add_comm m n,pow_add,mul_comm x y,← mul_assoc,← mul_assoc]
      exact Submodule.mul_mem_mul (h₂ j hj) hx

variable [Fintype T]

omit [Fintype T] in
theorem arith_block_map {z : R} {k : ℕ} (h : ∀ i, w i*z ∈ multiplierSpace w s * U^k) (n : ℕ) :
    ((Submodule.span K (Set.range w) * U^n : Submodule K R).map
      (LinearMap.mulRight K z)) ≤ multiplierSpace w s * U^(k+n) := by
  have h₁ (x) (hx : x ∈ Submodule.span K (Set.range w)) : x*z ∈ multiplierSpace w s * U^k := by
    induction hx using Submodule.span_induction with
    | mem _ ha => obtain ⟨i,rfl⟩ := ha;exact h i
    | zero => rw [zero_mul];exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [add_mul];exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ ha => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ ha
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.mul_le.mpr
  intro x hx y hy
  change x*y*z ∈ multiplierSpace w s * U^(k+n)
  rw [mul_right_comm x y z,pow_add,← mul_assoc]
  exact Submodule.mul_mem_mul (h₁ x hx) hy

theorem freeBlock_count [Nontrivial R]
    (h : MultiplicativeSeries V) (hu : U ≤ V^d) (hf : U.FG)
    (hw : Submodule.span K (Set.range w) = V^N) :
    ∃ s : Finset T, ∃ k : ℕ, FreeBlock U w s ∧ ∀ n : ℕ,
      finrank K ↥(V^N * U^n : Submodule K R) ≤
        s.card * finrank K ↥(U^(k+n) : Submodule K R) := by
  obtain ⟨s,hs,he⟩ := freeBlock_maximal U w
  obtain ⟨k,z,hz,hz',hh⟩ := arith_block_denominator (h.of_le hu) he Finset.univ
  refine ⟨s,k,hs,fun n => ?_⟩
  let A := V^N * U^n
  let f := LinearMap.mulRight K z
  have h₀ : A ≤ V^(N+d*n) := by
    rw [pow_add,pow_mul]
    exact Submodule.mul_le.mpr fun _ ha _ hb =>
      Submodule.mul_mem_mul ha (pow_le_pow_left hu n hb)
  have hz₁ : z ∈ V^(d*k) := by rw [pow_mul];exact pow_le_pow_left hu k hz
  have hi : Function.Injective (f.comp A.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply Subtype.ext
    by_contra h'
    exact h _ _ _ (h₀ a.prop) z hz₁ h' hz' ha
  have hr := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at hr
  have hl := arith_block_map (fun i => hh i (Finset.mem_univ i)) n
  rw [hw] at hl
  have : Module.Finite K ↥(U^(k+n) : Submodule K R) := Module.Finite.iff_fg.mpr (hf.pow _)
  have hf' : (multiplierSpace (F := K) w s).FG :=
    Submodule.fg_span (s.finite_toSet.image _)
  have : Module.Finite K ↥(multiplierSpace w s * U^(k+n) : Submodule K R) :=
    Module.Finite.iff_fg.mpr (hf'.mul (hf.pow _))
  exact hr.symm.le.trans ((Submodule.finrank_mono hl).trans (multiplierSpace_rank_le _ _ _))

end
end Bogomolov
