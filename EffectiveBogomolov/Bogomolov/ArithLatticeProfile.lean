import Bogomolov.ArithDyadicProfile
import Bogomolov.ArithLatticeCoordinates

/-! Independent number-field sections with simultaneous rational
coordinate bounds and a lower estimate on the sum of their levels. -/
namespace Bogomolov
open Set Finset Module Real
noncomputable section

variable {J L K : Type*} [Field K] [NumberField K] [Fintype L] [Fintype J]
    (M : Submodule ℤ (J → K)) [Module.Finite ℤ M] [Module.Free ℤ M]

def latticePoints (c : L → M →ₗ[ℤ] ℚ) (k : ℕ) :=
  M.subtype '' {z : M | ∀ i, |c i z| ≤ ((2:ℚ)^k)⁻¹}

omit [Module.Free ℤ M] [Fintype L] in
theorem latticePoints_rank (c : L → M →ₗ[ℤ] ℚ) (k : ℕ) :
    finrank ℤ (latticeLevel c k) ≤
      finrank ℚ K * finrank K (Submodule.span K (latticePoints M c k)) := by
  let N := latticeLevel c k
  let U := Submodule.span K (latticePoints M c k)
  let f := M.subtype.comp N.subtype
  have hi : Function.Injective f := M.subtype_injective.comp N.subtype_injective
  have h : N ≤ (U.restrictScalars ℤ).comap M.subtype := by
    apply Submodule.span_le.mpr
    exact fun z hz => Submodule.subset_span (s := latticePoints M c k) ⟨z,hz,rfl⟩
  exact arith_integral_rank_le U f hi fun z => h z.prop

variable [DecidableEq L] (b : Basis L ℤ M) (v : L → M)

omit [Module.Free ℤ M] in
theorem latticePoints_full (hb : b.det v ≠ 0)
    (hl : Fintype.card L = finrank ℚ K * Fintype.card J) :
    finrank K (Submodule.span K (latticePoints M (latticeCoordinates b v) 0)) = Fintype.card J := by
  let W := latticeLevel (latticeCoordinates b v) 0
  have h₁ (j : L) : v j ∈ W := by
    apply Submodule.subset_span
    intro i
    rw [latticeCoordinates_apply b v hb]
    split <;> norm_num
  have : Module.Finite ℤ W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  have h₂ := ((latticeCoordinates_independent b v hb).codRestrict W h₁).fintype_card_le_finrank
  rw [hl] at h₂
  have h₃ := h₂.trans (latticePoints_rank M (latticeCoordinates b v) 0)
  refine le_antisymm ?_ (Nat.le_of_mul_le_mul_left h₃ Module.finrank_pos)
  simpa using (Submodule.span K (latticePoints M (latticeCoordinates b v) 0)).finrank_le

theorem arith_lattice_select (hb : b.det v ≠ 0)
    (hl : Fintype.card L = finrank ℚ K * Fintype.card J) :
    ∃ (p : Fin (Fintype.card J) → ℕ) (x : Fin (Fintype.card J) → J → K),
      Antitone p ∧ LinearIndependent K x ∧
      (∀ i, x i ∈ M ∧ ∃ a : L → ℚ, (∀ l, |a l| ≤ ((2:ℚ)^(p i))⁻¹) ∧
        x i = ∑ l, (a l:K) • (v l).val) ∧
      log ((b.det v).natAbs:ℝ) ≤ finrank ℚ K *
        (((∑ i, (p i:ℝ)) + Fintype.card J) * log 2) := by
  let c := latticeCoordinates b v
  let f k := finrank K (Submodule.span K (latticePoints M c k))
  have hf (k) : f k ≤ Fintype.card J := by
    simpa [f] using (Submodule.span K (latticePoints M c k)).finrank_le
  obtain ⟨n,hn⟩ := lattice_count v c b (latticeCoordinates_independent b v hb) hb
    (latticeCoordinates_apply b v hb)
  obtain ⟨p,hp,hr,hs⟩ := arith_layer_profile f (latticePoints_full M b v hb hl) hf n
  obtain ⟨x,hx,hx'⟩ := arith_select_rank (K := K) (fun i => latticePoints M c (p i)) hr
  refine ⟨p,x,hp,hx,fun i => ?_,?_⟩
  · obtain ⟨z,hz,he⟩ := hx' i
    rw [← he]
    exact ⟨z.prop,(fun l => c l z),hz,latticeCoordinates_evaluate (K := K) b v hb z M.subtype⟩
  · have ht := Finset.sum_le_sum (s := Finset.range n) (fun k _ => latticePoints_rank M c k)
    rw [← Finset.mul_sum] at ht
    have h₁ := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (ht.trans (Nat.mul_le_mul_left _ hs)))
    have h₂ := log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hb)) (Nat.cast_le.mpr h₁)
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_sum,mul_assoc] at h₂
    exact h₂

end
end Bogomolov
