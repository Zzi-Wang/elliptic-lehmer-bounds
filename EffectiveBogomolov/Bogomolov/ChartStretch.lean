import Bogomolov.LinearMoments

/-! A rank-one change of Gaussian variables on an affine chart of
complex projective space, with both the complex and real Jacobians. -/
namespace Bogomolov
open MeasureTheory Real Matrix
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

theorem hermPair_add (u v w : I → ℂ) :
    hermPair u (v+w) = hermPair u v + hermPair u w := by
  simp [hermPair,mul_add,Finset.sum_add_distrib]

theorem hermPair_smul (u v : I → ℂ) (c : ℂ) :
    hermPair u (c • v) = c * hermPair u v := by
  simp [hermPair,Finset.mul_sum,mul_left_comm]

theorem hermPair_add_left (u v w : I → ℂ) :
    hermPair (u+v) w = hermPair u w + hermPair v w := by
  rw [← hermPair_star,hermPair_add,map_add,hermPair_star,hermPair_star]

theorem hermPair_smul_left (u v : I → ℂ) (c : ℂ) :
    hermPair (c • u) v = conj c * hermPair u v := by
  rw [← hermPair_star,hermPair_smul,map_mul,hermPair_star]

def chartRadius (z : I → ℂ) := Real.sqrt (1 + ∑ i, ‖z i‖^2)

theorem chartRadius_pos (z : I → ℂ) : 0 < chartRadius z := by
  unfold chartRadius
  positivity

theorem chartRadius_sq (z : I → ℂ) : chartRadius z ^ 2 = 1 + ∑ i, ‖z i‖^2 :=
  Real.sq_sqrt (by positivity)

theorem radius_pair (z : I → ℂ) : hermPair z z = (chartRadius z:ℂ)^2 - 1 := by
  rw [hermPair_self,← Complex.ofReal_pow,chartRadius_sq,Complex.ofReal_add,Complex.ofReal_one,
    add_sub_cancel_left]

theorem radius_complex (z : I → ℂ) : (chartRadius z:ℂ) ≠ 0 ∧ 1+(chartRadius z:ℂ) ≠ 0 := by
  have h := chartRadius_pos z
  exact ⟨by exact_mod_cast h.ne',by exact_mod_cast (show (0:ℝ) < 1 + chartRadius z by positivity).ne'⟩

def hermStretch (z : I → ℂ) (a : ℂ) : Module.End ℂ (I → ℂ) where
  toFun v := v + (a * hermPair z v) • z
  map_add' u v := by rw [hermPair_add,mul_add,add_smul]; abel
  map_smul' c v := by
    simp only [RingHom.id_apply,hermPair_smul,smul_add,smul_smul]
    rw [mul_left_comm a c]

theorem hermStretch_apply (z v : I → ℂ) (a : ℂ) :
    hermStretch z a v = v + (a * hermPair z v) • z := rfl

theorem stretch_pair (z u v : I → ℂ) (a : ℝ) :
    hermPair (hermStretch z (a:ℂ) u) (hermStretch z (a:ℂ) v) =
      hermPair u v + (2*(a:ℂ) + (a:ℂ)^2 * ((chartRadius z:ℂ)^2 - 1)) *
        hermPair u z * hermPair z v := by
  simp only [hermStretch_apply,hermPair_add,hermPair_add_left,hermPair_smul,hermPair_smul_left,
    map_mul,Complex.conj_ofReal,hermPair_star,radius_pair]
  ring

def grow (z : I → ℂ) := hermStretch z (((1 + chartRadius z)⁻¹ : ℝ):ℂ)
def shrink (z : I → ℂ) := hermStretch z ((-(chartRadius z * (1+chartRadius z))⁻¹ : ℝ):ℂ)

theorem grow_pair (z u v : I → ℂ) :
    hermPair (grow z u) (grow z v) = hermPair u v + hermPair u z * hermPair z v := by
  have h := (radius_complex z).2
  rw [grow,stretch_pair]
  push_cast
  field_simp
  ring

theorem shrink_pair (z u v : I → ℂ) :
    hermPair (shrink z u) (shrink z v) =
      hermPair u v - hermPair u z * hermPair z v / (chartRadius z:ℂ)^2 := by
  obtain ⟨h,k⟩ := radius_complex z
  rw [shrink,stretch_pair]
  push_cast
  field_simp
  ring


theorem stretch_cancel (z u : I → ℂ) : grow z (shrink z u) = u := by
  obtain ⟨h,k⟩ := radius_complex z
  unfold grow shrink
  rw [hermStretch_apply,hermStretch_apply,hermPair_add,hermPair_smul,radius_pair,
    add_assoc,← add_smul]
  push_cast
  rw [show -((chartRadius z:ℂ)*(1+chartRadius z))⁻¹ * hermPair z u +
        (1+(chartRadius z:ℂ))⁻¹ * (hermPair z u +
        -((chartRadius z:ℂ)*(1+chartRadius z))⁻¹ * hermPair z u *
          ((chartRadius z:ℂ)^2 - 1)) = 0 by field_simp; ring]
  rw [zero_smul,add_zero]

theorem hermStretch_det (z : I → ℂ) (a : ℂ) :
    (hermStretch z a).det = 1 + a * hermPair z z := by
  classical
  let b := Pi.basisFun ℂ I
  have he : LinearMap.toMatrix b b (hermStretch z a) =
      1 + Matrix.replicateCol Unit (a • z) * Matrix.replicateRow Unit (fun i => conj (z i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply,hermStretch_apply]
    simp only [b, Pi.basisFun_repr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.replicateCol_apply,
      Matrix.replicateRow_apply,hermPair]
    simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
    ring
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct,hermPair,Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm a]

theorem grow_det (z : I → ℂ) : (grow z).det = (chartRadius z : ℂ) := by
  rw [grow,hermStretch_det,radius_pair]
  have h := (radius_complex z).2
  push_cast
  field_simp
  ring

theorem conj_radius (z : I → ℂ) : chartRadius (fun i => conj (z i)) = chartRadius z := by
  simp [chartRadius]

theorem stretch_dot (z x u : I → ℂ) :
    grow (fun i => conj (z i)) x ⬝ᵥ u = x ⬝ᵥ grow z u := by
  unfold grow
  rw [hermStretch_apply,hermStretch_apply,conj_radius,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul]
  have he : hermPair (fun i => conj (z i)) x = x ⬝ᵥ z := by
    simp [hermPair,dotProduct,mul_comm]
  rw [he]
  change x ⬝ᵥ u + (_ * (x ⬝ᵥ z)) * hermPair z u =
    x ⬝ᵥ u + (_ * hermPair z u) * (x ⬝ᵥ z)
  ring

theorem stretch_norm (z x : I → ℂ) :
    (∑ i, ‖grow (fun j => conj (z j)) x i‖ ^ 2) =
      (∑ i, ‖x i‖^2) + ‖x ⬝ᵥ z‖^2 := by
  let w : I → ℂ := fun i => conj (z i)
  have h0 : hermPair x w = conj (x ⬝ᵥ z) := by simp [hermPair,w,dotProduct]
  have h1 : hermPair w x = x ⬝ᵥ z := by simp [hermPair,w,dotProduct,mul_comm]
  have h := grow_pair w x x
  rw [hermPair_self,hermPair_self,h0,h1,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h

theorem stretch_weight (z x : I → ℂ) :
    productWeight (grow (fun i => conj (z i)) x) = productWeight x * gaussWeight π (x ⬝ᵥ z) := by
  rw [productWeight_norm,stretch_norm,mul_add,Real.exp_add,productWeight_norm,gaussWeight]

end
end Bogomolov
