import Bogomolov.ArithConjugateRows
import Bogomolov.ArithSeriesDegree

/-! An absolute Siegel estimate for quotients presented by a rational
matrix over a fixed number field. The logarithmic loss per section
depends only on the rank and that field. -/
namespace Bogomolov
open Module NumberField Real Set
noncomputable section

variable {I X K F : Type*} [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] {P : X → I → F} {σ : K →+* F}

def conjugateEquiv (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [IsAlgClosed F] :
    Fin (finrank ℚ K) ≃ (K →ₐ[ℚ] F) :=
  (Fintype.equivFinOfCardEq (AlgHom.card ℚ K F)).symm

def siegelConstant (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] : ℝ :=
  normalizedHeight (finBasis ℚ K) + 2 * log (finrank ℚ K) + log 2 +
    absHeight (inverseEmbeddings (finBasis ℚ K) (conjugateEquiv K F))

theorem siegelConstant_nonneg (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] :
    0 ≤ siegelConstant K F := by
  have h₀ : 0 ≤ normalizedHeight (finBasis ℚ K) :=
    div_nonneg (Height.logHeight_nonneg _) (by positivity)
  have h₁ := log_natCast_nonneg (finrank ℚ K)
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact add_nonneg (by positivity) (absHeight_nonneg _)

theorem SeriesChart.siegel (C : SeriesChart P σ) (hr : 0 < arithRank P) :
    grassHeight (Submodule.span F (Set.range P)) ≤
      seriesDegree P + arithRank P * (log (arithRank P) + siegelConstant K F) := by
  let T := Fin (finrank ℚ K)
  let J := Fin (arithRank P)
  let w := finBasis ℚ K
  let e := conjugateEquiv K F
  have hD : 0 < finrank ℚ K := Module.finrank_pos
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0,hD⟩⟩
  have : Nonempty (Fin (arithRank P)) := ⟨⟨0,hr⟩⟩
  have hw : (w : T → K) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty (Fin (finrank ℚ K))›
    exact Function.ne_iff.mpr ⟨i,w.ne_zero i⟩
  let B := (integralBasis w C.minors_ne).reindex (Equiv.prodComm T J)
  have hl := conjugateRows_bound w e B C.minors_ne
  have hu := C.integral_degree_bound hw B
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hl hu
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  rw [C.height]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hD)
  unfold siegelConstant
  unfold w e at hl
  unfold w at hu
  linarith

theorem SeriesChart.average_estimate (C : SeriesChart P σ) (hr : 0 < arithRank P) :
    grassHeight (Submodule.span F (Set.range P)) / arithRank P ≤
      averageSlope P + (log (arithRank P) + siegelConstant K F) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr),mul_comm,mul_add,averageSlope_sum P hr]
  exact C.siegel hr

end
end Bogomolov
