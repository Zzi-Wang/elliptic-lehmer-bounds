import Bogomolov.ArithGaugeMinima
import Bogomolov.ArithConjugateRows

/-! A maximal minor at each embedding bounds the coordinates of
every original column of the presentation. -/
namespace Bogomolov
open Set Matrix Module
noncomputable section
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
    {A : J → I → K}

omit [Fintype I] in
theorem arch_minor_map (v : K →+* ℂ) (A : J → I → K) (b : J → I) :
    (Matrix.of fun i j => v (A i (b j))).det = v (minors A b) := by
  rw [← pivot_det, RingHom.map_det]
  rfl

theorem archChartDet_eq (v : K →+* ℂ) (A : J → I → K) :
    archChartDet v A = sSup (Set.range (fun b : J → I => ‖v (minors A b)‖)) := by
  simp only [archChartDet,arch_minor_map]

theorem archChartDet_le (v : K →+* ℂ) (A : J → I → K) (b : J → I) :
    ‖v (minors A b)‖ ≤ archChartDet v A := by
  rw [archChartDet_eq]
  exact le_csSup (finite_range _).bddAbove (Set.mem_range_self _)

theorem archChartDet_pos (v : K →+* ℂ) (h : minors A ≠ 0) : 0 < archChartDet v A := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  exact (norm_pos_iff.mpr ((map_ne_zero v).mpr hb)).trans_le (archChartDet_le _ _ b)

theorem archChartDet_column (v : K →+* ℂ) (h : minors A ≠ 0) :
    ∃ (b : J → I) (c : I → J → ℂ),
      ‖v (minors A b)‖ = archChartDet v A ∧ (∀ i j, ‖c i j‖ ≤ 1) ∧
      ∀ i j, (∑ k, c i k * v (A j (b k))) = v (A j i) := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  have hm : ∃ b, ‖v (minors A b)‖ = archChartDet v A := by
    rw [archChartDet_eq]
    exact (finite_range (fun b => ‖v (minors A b)‖)).isCompact.sSup_mem ⟨_,mem_range_self b⟩
  obtain ⟨b,hb⟩ := hm
  have hn : 0 < ‖v (minors A b)‖ := hb.symm ▸ archChartDet_pos v h
  have he : v (minors A b) ≠ 0 := norm_pos_iff.mp hn
  let c (i : I) (k : J) := v (replaceMinors A (coefficientColumn A i) (b,k)) / v (minors A b)
  refine ⟨b,c,hb,fun i j => ?_,fun i j => ?_⟩
  · unfold c
    rw [norm_div,div_le_one hn,replaceMinors_column,hb]
    exact archChartDet_le _ _ _
  · have h₀ := congrFun ((pivot A b).mulVec_cramer (coefficientColumn A i)) j
    rw [Matrix.mulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,pivot_det] at h₀
    have h₁ := congrArg v h₀
    rw [map_sum,map_mul] at h₁
    unfold c replaceMinors
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,div_eq_iff he,mul_comm (v (A j i))]
    apply Eq.trans _ h₁
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,mul_comm];rfl

theorem arch_det_uniform (A : Matrix J J ℂ) {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (Fintype.card J).factorial * M^(Fintype.card J) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hsign (σ : Equiv.Perm J) : ‖((Equiv.Perm.sign σ : ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
  rw [← Fintype.card_perm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [norm_mul,hsign,one_mul,norm_prod,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)

end
end Bogomolov
