import Bogomolov.ComplexGauss

/-! The product complex Gaussian and its mixed linear moments. -/
namespace Bogomolov
open MeasureTheory Real Set Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

def productWeight (z : I → ℂ) := ∏ i, gaussWeight π (z i)

theorem productWeight_pos (z : I → ℂ) : 0 < productWeight z :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem productWeight_continuous : Continuous (productWeight (I := I)) := by
  unfold productWeight gaussWeight
  fun_prop

theorem productWeight_norm (z : I → ℂ) :
    productWeight z = Real.exp (-π * ∑ i, ‖z i‖^2) := by
  rw [Finset.mul_sum,Real.exp_sum]
  rfl

theorem productWeight_mass : (∫ z : I → ℂ, productWeight z) = 1 := by
  rw [show productWeight (I := I) = fun z => ∏ i, gaussWeight π (z i) from rfl,
    integral_fintype_prod_volume_eq_pow (gaussWeight π), gaussWeight_mass,one_pow]

theorem productWeight_integrable : Integrable (productWeight (I := I)) :=
  Integrable.fintype_prod (f := fun _ => gaussWeight π) (μ := fun _ => volume)
    fun _ => gaussWeight_integrable pi_pos

theorem productWeight_lmass :
    (∫⁻ z : I → ℂ, ENNReal.ofReal (productWeight z)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal productWeight_integrable
      (ae_of_all _ (fun x => (productWeight_pos x).le)),productWeight_mass,ENNReal.ofReal_one]

variable [DecidableEq I]

def weightPair (i j k : I) (z : ℂ) :=
  (gaussWeight π z : ℂ) * (if k = i then conj z else 1) * (if k = j then z else 1)

omit [Fintype I] in
theorem weightPair_int (i j k : I) : Integrable (weightPair i j k) := by
  have hb := (gaussWeight_integrable Real.pi_pos).add gaussWeight_int_sq
  have hf : Continuous (weightPair i j k) := by
    have ha : Continuous (fun z : ℂ => (gaussWeight π z : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))
    have he : Continuous (fun z : ℂ => if k = i then conj z else 1) := by
      split_ifs
      · exact Complex.continuous_conj
      · exact continuous_const
    have hh : Continuous (fun z : ℂ => if k = j then z else 1) := by
      split_ifs
      · exact continuous_id
      · exact continuous_const
    exact (ha.mul he).mul hh
  refine hb.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h0 : 0 < gaussWeight π z := Real.exp_pos _
  have hz : gaussWeight π z * ‖z‖ ≤ gaussWeight π z + gaussWeight π z * ‖z‖^2 :=
    by nlinarith [mul_nonneg h0.le (sq_nonneg (‖z‖-1))]
  simp only [weightPair,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
  split_ifs <;> simp only [norm_one,Complex.norm_conj,mul_one,mul_assoc]
  · rw [← sq]; exact le_add_of_nonneg_left h0.le
  · exact hz
  · exact hz
  · exact le_add_of_nonneg_right (mul_nonneg h0.le (sq_nonneg _))

omit [Fintype I] in
theorem weightPair_diag (i : I) :
    (∫ z, weightPair i i i z) = ((π:ℂ))⁻¹ := by
  have he : weightPair i i i = fun z => ((gaussWeight π z * ‖z‖^2 : ℝ):ℂ) := by
    funext z
    rw [weightPair,ite_eq_left rfl,ite_eq_left rfl,mul_assoc,mul_comm (conj z) z,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rw [he,integral_complex_ofReal,gaussWeight_sq,Complex.ofReal_inv]

omit [Fintype I] in
theorem weightPair_other {i k : I} (hk : k ≠ i) :
    (∫ z, weightPair i i k z) = 1 := by
  simp only [weightPair,ite_eq_right hk,mul_one,integral_complex_ofReal,gaussWeight_mass,
    Complex.ofReal_one]

omit [Fintype I] in
theorem weightPair_off {i j : I} (hij : i ≠ j) :
    (∫ z, weightPair i j i z) = 0 := by
  have h : (fun z => weightPair i j i (-z)) = fun z => - weightPair i j i z := by
    funext z
    simp [weightPair,hij,gaussWeight]
  have ht := integral_neg_eq_self (weightPair i j i) volume
  rw [h,integral_neg] at ht
  exact neg_eq_self.mp ht


theorem weightPair_product (i j : I) (x : I → ℂ) :
    ∏ k, weightPair i j k (x k) = (productWeight x : ℂ) * conj (x i) * x j := by
  simp only [weightPair,Finset.prod_mul_distrib]
  simp [productWeight]

theorem weightPair_integrable (i j : I) :
    Integrable (fun x : I → ℂ => (productWeight x : ℂ) * conj (x i) * x j) := by
  simp_rw [← weightPair_product]
  exact Integrable.fintype_prod (f := weightPair i j) (μ := fun _ => volume)
    fun k => weightPair_int i j k

theorem weightPair_integral (i j : I) :
    (∫ x : I → ℂ, (productWeight x : ℂ) * conj (x i) * x j) =
      if i = j then ((π:ℂ))⁻¹ else 0 := by
  simp_rw [← weightPair_product]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℂ) (weightPair i j)]
  split
  · subst j
    rw [Finset.prod_eq_single i,weightPair_diag]
    · exact fun k _ hk => weightPair_other hk
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (weightPair_off h)

end
end Bogomolov
