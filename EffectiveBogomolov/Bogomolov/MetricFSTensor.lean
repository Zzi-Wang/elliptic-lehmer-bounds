import Bogomolov.MetricGraph

/-! Logarithmic potentials of tensor products. -/

open MvPolynomial
namespace Bogomolov
noncomputable section
variable {I J A α : Type*} [Fintype I] [Fintype J] {d m : ℕ}

theorem metric_energy_pos {z : I → ℂ} (hz : z ≠ 0) :
    0 < ∑ i, ‖z i‖^2 :=
  (pow_pos (coordNorm_pos complexValue hz) 2).trans_le (coordNorm_sq_le _ hz)

theorem metric_euclidean_scale {z : I → ℂ} (hz : z ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    euclideanLog complexValue (a • z) =
      Real.log ‖a‖ + euclideanLog complexValue z := by
  change Real.log (∑ i, ‖a * z i‖^2)/2 = Real.log ‖a‖ + Real.log (∑ i, ‖z i‖^2)/2
  simp_rw [norm_mul,mul_pow,← Finset.mul_sum]
  rw [Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (metric_energy_pos hz).ne',
    Real.log_pow]
  push_cast
  ring

theorem metric_euclidean_box {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    euclideanLog complexValue (boxCoords x y) =
      euclideanLog complexValue x + euclideanLog complexValue y := by
  have he : (∑ u : I × J, ‖boxCoords x y u‖^2) =
      (∑ i, ‖x i‖^2) * (∑ j, ‖y j‖^2) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    simp [boxCoords,mul_pow]
  change Real.log (∑ u, ‖boxCoords x y u‖^2)/2 =
    Real.log (∑ i, ‖x i‖^2)/2 + Real.log (∑ j, ‖y j‖^2)/2
  rw [he,Real.log_mul (metric_energy_pos hx).ne' (metric_energy_pos hy).ne',add_div]

variable [Fintype α]

def metricTensor (p : α → J → MvPolynomial I ℂ) (u : α → J) :=
  ∏ a, p a (u a)

omit [Fintype I] [Fintype J] in
theorem metricTensor_degree (p : α → J → MvPolynomial I ℂ)
    (hp : ∀ a j, (p a j).IsHomogeneous d) (u : α → J) :
    (metricTensor p u).IsHomogeneous (Fintype.card α * d) := by
  simpa [metricTensor] using IsHomogeneous.prod Finset.univ (fun a => p a (u a)) (fun _ => d)
    (fun _ _ => hp _ _)

omit [Fintype I] [Fintype J] in
theorem metricTensor_ne (p : α → J → MvPolynomial I ℂ)
    {x : I → ℂ} (hp : ∀ a, formsEval (p a) x ≠ 0) :
    formsEval (metricTensor p) x ≠ 0 := by
  choose u hu using fun a => Function.ne_iff.mp (hp a)
  refine Function.ne_iff.mpr ⟨u,?_⟩
  change eval x (∏ a, p a (u a)) ≠ 0
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => hu a

omit [Fintype I] in
theorem metricTensor_log [DecidableEq α] (p : α → J → MvPolynomial I ℂ)
    {x : I → ℂ} (hp : ∀ a, formsEval (p a) x ≠ 0) :
    euclideanLog complexValue (formsEval (metricTensor p) x) =
      ∑ a, euclideanLog complexValue (formsEval (p a) x) := by
  have he : (∑ u, ‖formsEval (metricTensor p) x u‖^2) =
      ∏ a, ∑ j, ‖formsEval (p a) x j‖^2 := by
    rw [Fintype.prod_sum (fun a j => ‖formsEval (p a) x j‖^2)]
    simp [formsEval,metricTensor,map_prod,Finset.prod_pow]
  change Real.log (∑ u, ‖formsEval (metricTensor p) x u‖^2)/2 =
    ∑ a, Real.log (∑ j, ‖formsEval (p a) x j‖^2)/2
  rw [he,Real.log_prod (fun a _ => (metric_energy_pos (hp a)).ne'),Finset.sum_div]

variable [AddCommGroup A] [DecidableEq I] {P : A → I → ℂ}
    (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (hQ : Q.represents P)

include hQ

theorem fsDifference_formula (p : J → MvPolynomial I ℂ)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ x, formsEval p (P x) ≠ 0)
    (x : polarizationSpace H) :
    fsDifference H Q p d x =
      euclideanLog complexValue (formsEval p (P (geoExp H x))) -
        d * Q.green complexValue (P (geoExp H x)) := by
  let z := P (geoExp H x)
  have he : (∑ j, metricLocalSection H Q (p j) d x ^ 2) =
      (∑ j, ‖formsEval p z j‖^2) * (Q.weight complexValue z ^ d)^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [metricLocalSection_eq H Q hQ (hp j),mul_pow]
      rfl
  rw [fsDifference,he,Real.log_mul (metric_energy_pos (hn _)).ne'
    (pow_ne_zero _ (pow_ne_zero _ (Q.weight_pos _ _).ne')),
    Real.log_pow,Real.log_pow,QuarticLift.weight,Real.log_exp]
  change _ = Real.log (∑ j, ‖formsEval p z j‖^2)/2 - d * Q.green complexValue z
  push_cast
  ring

theorem fsDifference_coordinate (x : polarizationSpace H) :
    fsDifference H Q X 1 x =
      euclideanLog complexValue (P (geoExp H x)) - Q.green complexValue (P (geoExp H x)) := by
  have h (a : A) : formsEval (X : I → MvPolynomial I ℂ) (P a) = P a := funext fun _ => eval_X _
  rw [fsDifference_formula H Q hQ X (isHomogeneous_X _) (fun a => by rw [h]; exact H.nonzero a),
    h,Nat.cast_one,one_mul]

theorem fsDifference_graph (p : J → MvPolynomial I ℂ)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ x, formsEval p (P x) ≠ 0)
    (x : polarizationSpace H) :
    fsDifference H Q (metricGraphForms p) (1+d) x =
      fsDifference H Q X 1 x + fsDifference H Q p d x := by
  have h (a) : formsEval (metricGraphForms p) (P a) ≠ 0 := by
    rw [metricGraphForms_eval]
    exact boxCoords_ne (H.nonzero a) (hn a)
  rw [fsDifference_formula H Q hQ _ (metricGraphForms_degree p hp) h,
    fsDifference_coordinate H Q hQ,fsDifference_formula H Q hQ _ hp hn,metricGraphForms_eval,
    metric_euclidean_box (H.nonzero _) (hn _),Nat.cast_add,Nat.cast_one]
  ring

theorem fsDifference_tensor [DecidableEq α] (p : α → J → MvPolynomial I ℂ)
    (hp : ∀ a j, (p a j).IsHomogeneous d) (hn : ∀ a x, formsEval (p a) (P x) ≠ 0)
    (x : polarizationSpace H) :
    fsDifference H Q (metricTensor p) (Fintype.card α*d) x =
      ∑ a, fsDifference H Q (p a) d x := by
  rw [fsDifference_formula H Q hQ _ (metricTensor_degree p hp)
    (fun y => metricTensor_ne p fun a => hn a y),metricTensor_log p (fun a => hn a _)]
  simp_rw [fun a => fsDifference_formula H Q hQ _ (hp a) (hn a) x]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end Bogomolov
