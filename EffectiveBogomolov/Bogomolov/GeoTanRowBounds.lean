import Bogomolov.GeoTanRows

/-! Uniform determinant bounds and measurability for framed
covectors. The estimate is linear in the norm of one varying row. -/
namespace Bogomolov
open Set Module Matrix MeasureTheory Equiv
noncomputable section
variable {ι E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (L : GeoRows ι E)

def geoRowBound (L : GeoRows ι E) :=
  (Fintype.card (Perm ι):ℝ) * ∏ i, ‖L i‖

def geoTestBound (L : GeoRows ι E) (i : ι) :=
  (Fintype.card (Perm ι):ℝ) * ∏ j ∈ Finset.univ.erase i, ‖L j‖

theorem geoRowMatrix_bound {T : ι → E} (hT : Orthonormal ℝ T) :
    ‖(geoRowMatrix L T).det‖ ≤ geoRowBound L := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Perm ι, ∏ i, ‖L i‖ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hs : ‖((σ.sign:ℤ):ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod,← Equiv.prod_comp σ (fun i => ‖L i‖)]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      exact ((L (σ i)).le_opNorm (T i)).trans_eq (by rw [hT.1,mul_one])
    _ = _ := by simp [geoRowBound]

theorem geoRowTest_bound {T : ι → E} (hT : Orthonormal ℝ T) (i : ι) (a : E →L[ℝ] ℝ) :
    ‖geoRowTest L T i a‖ ≤ geoTestBound L i * ‖a‖ := by
  apply (geoRowMatrix_bound (Function.update L i a) hT).trans_eq
  have he : (∏ j ∈ Finset.univ.erase i, ‖Function.update L i a j‖) =
      ∏ j ∈ Finset.univ.erase i, ‖L j‖ :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [geoRowBound,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),he,Function.update_self,
    geoTestBound,mul_comm ‖a‖,mul_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]

theorem geoRowMatrix_measurable {M : X → GeoRows ι E} {T : X → ι → E}
    (hm : ∀ i, Measurable fun x => M x i) (hT : ∀ i, Measurable fun x => T x i) :
    Measurable (fun x => (geoRowMatrix (M x) (T x)).det) := by
  simp only [Matrix.det_apply',geoRowMatrix,Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  intro i _
  exact (show Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) by fun_prop).measurable.comp
    ((hm _).prodMk (hT _))

theorem geoRowTest_measurable {T : X → ι → E} (hT : ∀ i, Measurable fun x => T x i)
    (i : ι) {a : X → E →L[ℝ] ℝ} (ha : Measurable a) :
    Measurable (fun x => geoRowTest L (T x) i (a x)) := by
  refine geoRowMatrix_measurable (M := fun x => Function.update L i (a x)) ?_ hT
  intro j
  by_cases h : j = i
  · simpa [h] using ha
  · simp only [Function.update_of_ne h]
    exact measurable_const

end
end Bogomolov