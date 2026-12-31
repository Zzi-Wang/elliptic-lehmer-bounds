import Bogomolov.ArithResidueGrowth

/-! Replication estimate for arbitrary subseries. A fixed padding
linear series permits m^r independent repetitions up to a boundary
term of order n^(r−1). The integer version avoids division by n. -/
namespace Bogomolov
open Module Filter Finset
noncomputable section

theorem replication_sum {l m n r C B X Y : ℕ} (a : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hl : l ≤ n) (hx : X ≤ (∑ j ∈ range l, a j) + B)
    (hy : (∑ j ∈ range l, ∑ s ∈ range m, b j s) ≤ Y)
    (h : ∀ j < l, ∀ s < m, m^r * n * a j ≤ n*b j s + m^r*C*n^r) :
    m^(r+1) * n * X ≤ n*Y + m^(r+1)*(C+B+1)*n^(r+1) := by
  have he (j : ℕ) (hj : j ∈ range l) :
      m^(r+1)*n*a j ≤ n*(∑ s ∈ range m, b j s) + m^(r+1)*C*n^r := by
    have h₁ := sum_le_sum (s := range m) (fun s hs => h j (mem_range.mp hj) s (mem_range.mp hs))
    rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at h₁
    rw [show m^(r+1)*n*a j = m*(m^r*n*a j) by ring,
      show m^(r+1)*C*n^r = m*(m^r*C*n^r) by ring]
    exact h₁
  have h₂ := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h₂
  have h₃ : m^(r+1)*n*(∑ j ∈ range l, a j) ≤ n*Y + m^(r+1)*C*n^(r+1) := by
    refine h₂.trans (add_le_add (Nat.mul_le_mul_left _ hy) ?_)
    exact (Nat.mul_le_mul_right _ hl).trans_eq (by ring)
  have ht : m^(r+1)*n*B ≤ m^(r+1)*B*n^(r+1) := by
    rw [mul_right_comm _ n B]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  apply (Nat.mul_le_mul_left (m^(r+1)*n) hx).trans
  rw [mul_add]
  exact (Nat.add_le_add h₃ ht).trans (by
    rw [show n*Y + m^(r+1)*(C+B+1)*n^(r+1) =
      n*Y + m^(r+1)*C*n^(r+1) + m^(r+1)*B*n^(r+1) + m^(r+1)*n^(r+1) by ring]
    exact Nat.le_add_right _ _)

variable {K R L : Type*} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]

def PowerReplication (U : Submodule K R) (r C : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p ≤ n, ∀ M : Submodule K R, M ≤ U^p → ∀ m : ℕ, 0 < m →
    ∀ k ≥ m*C, m^r * n * finrank K M ≤
      n * finrank K ↥(M^m * U^k : Submodule K R) + m^r*C*n^r

theorem replication_zero {V : Submodule K L} (hv : V.FG) (h : PowerOrder V 0) :
    ∃ C, PowerReplication V 0 C := by
  have hv' := h.ne_bot
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hv'
  obtain ⟨d,_,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,fun n _ p _ M hM m hm k hk => ?_⟩
  rw [pow_zero,one_mul]
  by_cases hz : M = ⊥
  · subst M
    simp
  obtain ⟨z,hz,hz'⟩ := M.ne_bot_iff.mp hz
  have : Module.Finite K ↥(V^p : Submodule K L) := Module.Finite.iff_fg.mpr (hv.pow _)
  have hM' := Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hM)
  have : Module.Finite K ↥(M^m*V^k : Submodule K L) :=
    Module.Finite.iff_fg.mpr ((hM'.pow _).mul (hv.pow _))
  have h₁ : finrank K M ≤ finrank K ↥(V^k : Submodule K L) := by
    have he' : powerSize V (p+k) = powerSize V k := by
      have hk' := (Nat.le_mul_of_pos_left N hm).trans hk
      exact (hN _ (hk'.trans (Nat.le_add_left k p))).trans (hN _ hk').symm
    exact (Submodule.finrank_mono hM).trans
      ((power_rank_monotone hv hx hx' (Nat.le_add_right p k)).trans_eq (Int.ofNat_inj.mp he'))
  have h₂ : (V^k : Submodule K L).map (LinearMap.mulLeft K (z^m)) ≤ M^m*V^k := by
    rintro _ ⟨a,ha,rfl⟩
    exact Submodule.mul_mem_mul (M.pow_mem_pow hz _) ha
  have h₃ := Submodule.finrank_mono h₂
  rw [arith_map_rank_eq _ _ (show Function.Injective (LinearMap.mulLeft K (z^m)) from
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero m hz') h)] at h₃
  exact (Nat.mul_le_mul_left n (h₁.trans h₃)).trans (Nat.le_add_right _ _)


theorem replication_step [IsDomain R] {U : Submodule K R} {g : R} {e : R →ₐ[K] L}
    {N r C : ℕ} (hu : U.FG) (hg : g ≠ 0) (hg' : g ∈ U) (he : e g = 0)
    (h : SliceKernel U e g N) (hrep : PowerReplication (U.map e.toLinearMap) r C) :
    PowerReplication U (r+1) (C+finrank K ↥(U^N : Submodule K R)+1) := by
  intro n hn p hp M hM m hm k hk
  have : Module.Finite K ↥(U^p : Submodule K R) := Module.Finite.iff_fg.mpr (hu.pow _)
  have hf := Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hM)
  have hk' : m*C+m ≤ k := by
    simp only [Nat.mul_add,Nat.mul_one] at hk
    omega
  let X (j : ℕ) := (slices M U g p j).map e.toLinearMap
  let V := U.map e.toLinearMap
  let a (j : ℕ) := finrank K (X j)
  let b (j s : ℕ) := finrank K ↥((X j)^m * V^(k-s) : Submodule K L)
  apply replication_sum (l := p-N) a b (by omega)
    (h.rank_estimate hu hg' hg he hM)
    (residue_power_lower hu hf hg hg' he p (p-N) hm (by omega))
  intro j _ s hs
  have h₁ : X j ≤ V^(p-j) := by
    unfold V
    rw [← Submodule.map_pow]
    exact Submodule.map_mono (slices_le ..)
  exact hrep n hn _ ((Nat.sub_le _ _).trans hp) _ h₁ m hm (k-s) (by omega)

end
end Bogomolov
