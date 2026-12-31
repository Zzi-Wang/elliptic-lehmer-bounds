import Bogomolov.ArithLatticeCov

/-! Absolute Siegel estimate for projective linear series with
arbitrary conjugation-invariant archimedean norms. The error per
section is logarithmic in rank, uniformly over all norm choices. -/
namespace Bogomolov
open Module Matrix Set Real
noncomputable section

variable {K F I J : Type*} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [Fintype J] [DecidableEq J]

def weightedSiegelConstant (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] :=
  3 * log (finrank ℚ K) + 4 * log 2 +
    absHeight (inverseEmbeddings (finBasis ℚ K) (conjugateEquiv K F)) +
    log (archColumnBound (finBasis ℚ K) (conjugateEquiv K ℂ))

def archDetShift (A : J → I → K) (G : ConjugateGauge K J) : ℝ :=
  (∑ t, ((G.gauge (conjugateEquiv K ℂ t).toRingHom).logDet -
    archChartLog (conjugateEquiv K ℂ t).toRingHom A)) / finrank ℚ K

theorem weightedSiegelConstant_nonneg (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] :
    0 ≤ weightedSiegelConstant K F := by
  unfold weightedSiegelConstant
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _))
    (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))) (absHeight_nonneg _))
    (log_nonneg (archColumnBound_one _ _))

theorem weighted_siegel (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Nonempty J] {A : J → I → K} (hA : minors A ≠ 0)
    (G : ConjugateGauge K J) :
    ∃ (α : Fin (Fintype.card J) → ℝ) (x : Fin (Fintype.card J) → J → K),
      Antitone α ∧ LinearIndependent K x ∧
      (∀ i, x i ∈ columnLattice A (finBasis ℚ K) ∧ ∀ v, (G.gauge v).size (v ∘ x i) ≤ exp (-α i)) ∧
      normalizedHeight (minors A) + archDetShift A G ≤
        (∑ i, α i) + Fintype.card J * (2*log (Fintype.card J) + weightedSiegelConstant K F) := by
  let T := Fin (finrank ℚ K)
  let w := finBasis ℚ K
  let e := conjugateEquiv K ℂ
  let e' := conjugateEquiv K F
  let B := (integralBasis w hA).reindex (Equiv.prodComm T J)
  have hB : (archBasisMatrix e (fun k => (B k).val)).det ≠ 0 := embeddingBasis_det_ne w e B hA
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0,hd⟩⟩
  have := columnLattice_finite A w
  obtain ⟨α,x,ha,hx,hu,hl⟩ := G.independent e B hB
  refine ⟨α,x,ha,hx,hu,?_⟩
  have h₁ := conjugateRows_bound w e' B hA
  have h₂ := arch_lattice_height (F := F) w e B hA
  have h₃ : log ‖(archBasisMatrix e (fun k => (B k).val)).det‖ =
      archBasisHeight w e B := rfl
  rw [h₃] at hl
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h₁ h₂ hl
  rw [log_mul (by positivity) (by positivity)] at h₂ hl
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd)
  rw [archDetShift,Finset.sum_sub_distrib,mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  unfold weightedSiegelConstant
  unfold w e e' at *
  linarith

variable {X : Type*} {P : X → I → F} {σ : K →+* F}

def SeriesChart.weightedDegree (C : SeriesChart P σ)
    (G : ConjugateGauge K (Fin (arithRank P))) : ℝ :=
  grassHeight (Submodule.span F (Set.range P)) + archDetShift C.table G

theorem SeriesChart.weighted_siegel (C : SeriesChart P σ)
    (G : ConjugateGauge K (Fin (arithRank P))) (hr : 0 < arithRank P) :
    ∃ (α : Fin (arithRank P) → ℝ) (x : Fin (arithRank P) → Fin (arithRank P) → K),
      Antitone α ∧ LinearIndependent F (C.section ∘ x) ∧
      (∀ i, x i ∈ columnLattice C.table (finBasis ℚ K) ∧
        ∀ v, (G.gauge v).size (v ∘ x i) ≤ exp (-α i)) ∧
      C.weightedDegree G ≤ (∑ i, α i) +
        arithRank P * (2*log (arithRank P) + weightedSiegelConstant K F) := by
  have : Nonempty (Fin (arithRank P)) := ⟨⟨0,hr⟩⟩
  obtain ⟨α,x,ha,hx,hu,hl⟩ := Bogomolov.weighted_siegel F C.minors_ne G
  let e := (finCongr (Fintype.card_fin (arithRank P))).symm
  refine ⟨α ∘ e,x ∘ e,fun _ _ h => ha (show e _ ≤ e _ from h),
    C.section_independent (hx.comp e e.injective),fun i => hu _,?_⟩
  rw [weightedDegree,C.height]
  simp only [Function.comp_apply,Equiv.sum_comp e α]
  simpa only [Fintype.card_fin] using hl

end
end Bogomolov
