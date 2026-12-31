import Bogomolov.ArithGaugeRational

/-! Simultaneous integral rows with a prescribed lower volume bound.
The radius can be taken arbitrarily large, allowing for negative
successive slopes. -/
namespace Bogomolov
open Matrix Set Real
noncomputable section

theorem arith_log_body {T : Type*} [Fintype T] {x : T → ℝ} {u v w D : ℝ} {n : ℕ}
    (hx : ∀ t, 0 < x t) (hv : 0 < v) (hw : 0 < w) (hd : 0 < D)
    (h₁ : (∏ t, x t) ≤ 2^n*u*v)
    (h₂ : u*D^n ≤ 2^(n+1)*w) :
    (∑ t, log (x t)) + n * log D ≤
      log v + log w + (2*(n:ℝ)+1)*log 2 := by
  have hp : 0 < ∏ t, x t := Finset.prod_pos fun _ _ => hx _
  have he : (∏ t, x t) * D^n ≤ (2:ℝ)^n * v * (2^(n+1)*w) := by
    apply (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hd.le n)).trans
    exact le_trans (le_of_eq (show (2:ℝ)^n*u*v*D^n = 2^n*v*(u*D^n) by ring))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hl := log_le_log (by positivity) he
  rw [log_mul hp.ne' (by positivity),log_prod (fun t _ => (hx t).ne'),log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) hv.ne',
    log_mul (by positivity) hw.ne',log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hl
  linarith

variable {K J T : Type*} [Field K] [NumberField K] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T]

theorem ConjugateGauge.integral_body (G : ConjugateGauge K J) (e : T ≃ (K →ₐ[ℚ] ℂ))
    (B : J × T → J → K) (hB : (archBasisMatrix e B).det ≠ 0) (R : ℝ) :
    ∃ (D : ℝ) (Z : Matrix (J × T) (J × T) ℤ), 0 < D ∧ R ≤ D ∧ Z.det ≠ 0 ∧
      (∀ i v, (G.gauge v).size (archCombination v B (fun l => (Z i l:ℝ))) ≤ D) ∧
      (∑ t, (G.gauge (e t).toRingHom).logDet) + Fintype.card (J × T)*log D ≤
        log ‖(archBasisMatrix e B).det‖ + log (Z.det.natAbs:ℝ) +
          (2*(Fintype.card (J × T):ℝ)+1)*log 2 := by
  have : Finite (K →+* ℂ) :=
    Finite.of_equiv T (e.trans (RingHom.equivRatAlgHom K ℂ).symm)
  obtain ⟨M,hm,hm'⟩ := G.real_rows e B hB
  have h₁ (t) := (G.gauge (e t).toRingHom).unitDet_pos
  have h₂ : M.det ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero,zero_mul] at hm'
    exact (Finset.prod_pos (fun t _ => h₁ t)).not_ge hm'
  obtain ⟨D,Z,hd,hr,hz,hu,he⟩ := G.integer_rows B M h₂ hm R
  refine ⟨D,Z,hd,hr,hz,hu,?_⟩
  have hl := arith_log_body h₁ (norm_pos_iff.mpr hB)
    (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) hd hm' he
  rw [show (Z.det.natAbs:ℝ) = |(Z.det:ℝ)| by simp]
  exact hl

end
end Bogomolov
