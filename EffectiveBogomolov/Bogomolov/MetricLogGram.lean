import Bogomolov.MetricOrthonormalize

/-! The derivative of the logarithm of a positive Hermitian
determinant. We conjugate by a fixed normalization at the base point
before differentiating, so only the trace of the variation occurs. -/

open Matrix Filter Set Topology
open scoped ComplexConjugate ComplexOrder
namespace Bogomolov
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {t : ℝ}
    {G : ℝ → Matrix J J ℂ} {R : Matrix J J ℂ}

omit [Fintype J] [DecidableEq J] in
theorem metricPermutation_moved (σ : Equiv.Perm J) (hσ : σ ≠ 1) (i : J) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  by_cases hj : j = i
  · subst j
    change σ i = i
    by_contra hi
    exact hi (σ.injective (h _ hi))
  · exact h j hj

theorem metricComplexDet_deriv (h : G t = 1)
    (hd : ∀ i j, HasDerivAt (fun s => G s i j) (R i j) t) :
    HasDerivAt (fun s => (G s).det) R.trace t := by
  let k := fun σ : Equiv.Perm J => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let d := fun σ : Equiv.Perm J => k σ * ∑ i : J,
    (∏ j ∈ Finset.univ.erase i, G t (σ j) j) * R (σ i) i
  have h' (σ : Equiv.Perm J) : HasDerivAt
      (fun s => k σ * ∏ i, G s (σ i) i) (d σ) t :=
    (HasDerivAt.fun_finsetProd (f := fun i s => G s (σ i) i)
      (f' := fun i => R (σ i) i) (u := Finset.univ) (fun i _ => hd _ _)).const_mul _
  have he : (∑ σ, d σ) = R.trace := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun σ _ hσ => ?_)]
    · simp [d,h,k,Matrix.trace,Matrix.one_apply]
    · unfold d
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨j,hj,hm⟩ := metricPermutation_moved σ hσ i
      have hj' := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hj' (by simp [h,hm]),zero_mul]
  simp only [Matrix.det_apply']
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => h' σ)).congr_deriv he

def metricLogGram (G : Matrix J J ℂ) := -Real.log G.det.re / 2

theorem metricLogGram_deriv (h : G t = 1)
    (hd : ∀ i j, HasDerivAt (fun s => G s i j) (R i j) t) :
    HasDerivAt (fun s => metricLogGram (G s)) (-R.trace.re/2) t := by
  have hv : HasDerivAt (fun s => (G s).det.re) R.trace.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (metricComplexDet_deriv h hd)
  exact (((hv.log (by simp [h])).neg).div_const _).congr_deriv (by simp [h])

theorem metricLogGram_change {M Z : Matrix J J ℂ}
    (hM : M.PosDef) (hZ : Z.det ≠ 0) :
    metricLogGram (Zᴴ * M * Z) = metricLogGram M - Real.log ‖Z.det‖ := by
  have hm := (Complex.pos_iff.mp hM.det_pos).1
  rw [metricLogGram,metricLogGram,det_mul,det_mul,det_conjTranspose,
    Complex.star_def,mul_right_comm,mul_comm (conj Z.det),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hZ)) hm.ne',Real.log_pow]
  push_cast
  ring

end
end Bogomolov
