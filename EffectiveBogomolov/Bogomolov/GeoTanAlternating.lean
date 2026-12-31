import Bogomolov.GeoTanPairSign
import Bogomolov.GeoTanRows

/-! Alternating product of a symplectic form. In any real basis
it expands into a finite sum of determinants with coefficients
that are products of symplectic pairings. -/
namespace Bogomolov
open Set Module Matrix Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (J : E ≃ₗᵢ[ℝ] E) {d : ℕ}

def geoAlternating (T : GeoPair d → E) :=
  ∑ σ : Perm (GeoPair d), ((σ.sign:ℤ):ℝ) *
    ∏ i, ⟪J (T (σ (.inl i))),T (σ (.inr i))⟫

theorem geoPairFrame_value (hJ : ∀ x, J (J x) = -x) {T : Fin d → E}
    (ho : Orthonormal ℝ (geoPairFrame J T)) (i j : GeoPair d) :
    ⟪J (geoPairFrame J T i),geoPairFrame J T j⟫ = geoPairValue i j := by
  cases i with
  | inl i =>
    change ⟪geoPairFrame J T (.inr i),geoPairFrame J T j⟫ = _
    rw [orthonormal_iff_ite.mp ho]
    cases j <;> simp [geoPairValue]
  | inr i =>
    change ⟪J (J (T i)),geoPairFrame J T j⟫ = _
    rw [hJ,inner_neg_left]
    change -⟪geoPairFrame J T (.inl i),geoPairFrame J T j⟫ = _
    rw [orthonormal_iff_ite.mp ho]
    cases j <;> simp [geoPairValue]
    split <;> simp

theorem geoAlternating_frame (hJ : ∀ x, J (J x) = -x) {T : Fin d → E}
    (ho : Orthonormal ℝ (geoPairFrame J T)) :
    geoAlternating J (geoPairFrame J T) = geoOrientationFactor d := by
  simp only [geoAlternating,geoPairFrame_value J hJ ho,geoOrientationFactor,geoPairTerm]

variable (b : Basis ι ℝ E)

theorem geo_pair_expansion (x y : E) :
    ⟪J x,y⟫ = ∑ p : ι × ι, ⟪J (b p.1),b p.2⟫ * (b.repr x p.1 * b.repr y p.2) := by
  conv_lhs => rw [← b.sum_repr x,← b.sum_repr y,map_sum,sum_inner]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

variable [FiniteDimensional ℝ E]

def geoPairRows (p : Fin d → ι × ι) : GeoRows (GeoPair d) E :=
  Sum.elim (fun i => (b.coord (p i).1).toContinuousLinearMap)
    (fun i => (b.coord (p i).2).toContinuousLinearMap)

def geoPairWeight (p : Fin d → ι × ι) := ∏ i, ⟪J (b (p i).1),b (p i).2⟫

theorem geoAlternating_expansion (T : GeoPair d → E) :
    geoAlternating J T = ∑ p : Fin d → ι × ι, geoPairWeight J b p *
      (geoRowMatrix (geoPairRows b p) T).det := by
  classical
  let M := fun p => geoRowMatrix (geoPairRows b p) T
  have hd (p : Fin d → ι × ι) : (M p).det =
      ∑ σ : Perm (GeoPair d), ((σ.sign:ℤ):ℝ) * ∏ i, M p i (σ i) := by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    rfl
  change geoAlternating J T = ∑ p, geoPairWeight J b p * (M p).det
  simp only [geoAlternating,hd,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_congr rfl (fun i _ => geo_pair_expansion J b (T (σ (.inl i))) (T (σ (.inr i))))]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum_type]
  have he (i : ι) (x : E) : (b.coord i).toContinuousLinearMap x = b.repr x i := rfl
  simp only [geoPairWeight,M,geoRowMatrix,Matrix.of_apply,geoPairRows,Sum.elim_inl,Sum.elim_inr,
    he,Finset.prod_mul_distrib]
  ring

end
end Bogomolov