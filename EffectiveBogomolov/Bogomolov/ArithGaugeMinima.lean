import Bogomolov.ArithGaugeProfile

/-! A determinant form of the absolute successive-minima estimate
for arbitrary complex norms invariant under conjugation. -/
namespace Bogomolov
open Set Module Matrix Real
noncomputable section

variable {J T K : Type*} [Field K] [NumberField K] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] {M : Submodule ℤ (J → K)}
    [Module.Finite ℤ M] [Module.Free ℤ M]

def gaugeSlope (N : ℕ) (D : ℝ) (k : ℕ) :=
  k * log 2 - (log N + log D)

theorem gaugeSlope_exp {N k : ℕ} {D : ℝ} (hn : 0 < N) (hd : 0 < D) :
    exp (-gaugeSlope N D k) = N*D*((2:ℝ)^k)⁻¹ := by
  rw [gaugeSlope,neg_sub,exp_sub,exp_add,exp_log (by positivity),exp_log hd,
    ← log_pow,exp_log (by positivity),div_eq_mul_inv]

theorem gaugeSlope_combine {r d N : ℕ} {D w a b : ℝ} {p : Fin r → ℕ}
    (hn : N = d*r) (hN : 0 < N)
    (h₁ : a + N*log D ≤ b + w + (2*(N:ℝ)+1)*log 2)
    (h₂ : w ≤ d * (((∑ i, (p i:ℝ))+r)*log 2)) :
    a - b ≤ d * ((∑ i, gaugeSlope N D (p i)) + r*(log N + 4*log 2)) := by
  simp only [gaugeSlope,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₀ := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ N from by exact_mod_cast hN) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [hn,Nat.cast_mul] at h₁ h₀ ⊢
  linarith

theorem ConjugateGauge.independent [Nonempty J] (G : ConjugateGauge K J)
    (e : T ≃ (K →ₐ[ℚ] ℂ)) (B : Basis (J × T) ℤ M)
    (hB : (archBasisMatrix e (fun k => (B k).val)).det ≠ 0) :
    ∃ (α : Fin (Fintype.card J) → ℝ) (x : Fin (Fintype.card J) → J → K),
      Antitone α ∧ LinearIndependent K x ∧
      (∀ i, x i ∈ M ∧ ∀ v, (G.gauge v).size (v ∘ x i) ≤ exp (-α i)) ∧
      (∑ t, (G.gauge (e t).toRingHom).logDet) -
        log ‖(archBasisMatrix e (fun k => (B k).val)).det‖ ≤
      finrank ℚ K * ((∑ i, α i) + Fintype.card J *
        (log (Fintype.card (J × T)) + 4*log 2)) := by
  have hl : Fintype.card (J × T) = finrank ℚ K * Fintype.card J := by
    rw [Fintype.card_prod,Fintype.card_congr e,AlgHom.card,Nat.mul_comm]
  have hN : 0 < Fintype.card (J × T) := by
    rw [hl]
    exact Nat.mul_pos Module.finrank_pos Fintype.card_pos
  obtain ⟨D,Z,hd,_,hz,hu,he⟩ := G.integral_body e (fun k => (B k).val) hB 1
  obtain ⟨p,x,hp,hx,hu',he'⟩ := G.select B hd hz hl hu
  refine ⟨fun i => gaugeSlope (Fintype.card (J × T)) D (p i),x,?_,hx,fun i => ?_,
    gaugeSlope_combine hl hN he he'⟩
  · intro i j hij
    exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp hij))
      (log_nonneg (by norm_num))) le_rfl
  · rw [gaugeSlope_exp hN hd]
    exact hu' i

end
end Bogomolov
