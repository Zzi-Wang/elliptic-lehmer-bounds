import Bogomolov.MetricDensityLimit

/-! Local complex evaluations in a chosen homogeneous representative.
Changing that representative may change a unit scalar. Their norms
and all sesquilinear products are intrinsic and continuous. -/

open Set Filter Topology Module MeasureTheory MvPolynomial
open scoped ComplexConjugate
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype J]

def metricCoefSum (p : J → MvPolynomial I ℂ) (z : J → ℂ) :=
  ∑ j, z j • p j

theorem metricCoefSum_homogeneous {p : J → MvPolynomial I ℂ} {n : ℕ}
    (hp : ∀ j, (p j).IsHomogeneous n) (z : J → ℂ) :
    (metricCoefSum p z).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i _ => by rw [smul_eq_C_mul]; exact (hp i).C_mul _

theorem metricCoefSum_eval (p : J → MvPolynomial I ℂ) (z : J → ℂ) (x : I → ℂ) :
    eval x (metricCoefSum p z) = ∑ j, z j * eval x (p j) := by
  rw [metricCoefSum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul,map_mul,eval_C]

variable [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) (F : E → ℝ) (t : ℝ)
    {n : ℕ}

def metricPointFactor (n : ℕ) (x : E) : ℝ :=
  Q.weight complexValue (P (geoUniform H e x)) ^ n * Real.exp (-(n:ℝ)*t*F x)

def metricScaledEval (n : ℕ) (x : E) (p : MvPolynomial I ℂ) : ℂ :=
  eval (P (geoUniform H e x)) p * (metricPointFactor H Q e F t n x : ℂ)

omit [FiniteDimensional ℝ E] in
theorem metricPointFactor_pos (n : ℕ) (x : E) : 0 < metricPointFactor H Q e F t n x :=
  mul_pos (pow_pos (Q.weight_pos _ _) n) (Real.exp_pos _)

omit [FiniteDimensional ℝ E] in
theorem metricScaledEval_sum (n : ℕ) (x : E) (p : J → MvPolynomial I ℂ) (z : J → ℂ) :
    metricScaledEval H Q e F t n x (metricCoefSum p z) =
      ∑ j, z j * metricScaledEval H Q e F t n x (p j) := by
  simp only [metricScaledEval,metricCoefSum_eval,Finset.sum_mul,mul_assoc]

omit [FiniteDimensional ℝ E] in
include hQ in
theorem metricScaledEval_sq (x : E) {p : MvPolynomial I ℂ} (hp : p.IsHomogeneous n) :
    ‖metricScaledEval H Q e F t n x p‖^2 = geoWeightedSection H Q e F t p n x := by
  rw [metricScaledEval,norm_mul,Complex.norm_of_nonneg (metricPointFactor_pos H Q e F t n x).le,
    geoWeightedSection,metricLocalSection,geoClass,
    Q.sectionNorm_mk _ hp (Q.valid_of_represents hQ _),metricPointFactor,← mul_assoc ‖eval _ p‖]
  rfl

def metricLocalGram (p : J → MvPolynomial I ℂ) (n : ℕ) (x : E) :=
  let v := metricScaledEval H Q e F t n x
  Matrix.of fun i j => conj (v (p i)) * v (p j)

theorem metricPolarization_complex (a b : ℂ) :
    conj a * b = (((‖a+b‖^2:ℝ):ℂ) - ((‖a-b‖^2:ℝ):ℂ) -
      Complex.I * (((‖a+Complex.I*b‖^2:ℝ):ℂ) - ((‖a-Complex.I*b‖^2:ℝ):ℂ))) / 4 := by
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_add,map_mul,Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit [Fintype J] in
include hQ in
theorem metricLocalGram_continuous {p : J → MvPolynomial I ℂ}
    (hp : ∀ i, (p i).IsHomogeneous n) (hF : ContDiff ℝ 2 F) :
    Continuous (metricLocalGram H Q e F t p n) := by
  let v := fun x => metricScaledEval H Q e F t n x
  have hs (i j : J) (c : ℂ) :
      Continuous (fun x => ((‖v x (p i) + c * v x (p j)‖^2:ℝ):ℂ)) := by
    let q := p i + C c * p j
    have hq : q.IsHomogeneous n := (hp i).add ((hp j).C_mul _)
    have h := (geoWeightedSection_smooth H Q hQ e F t hq hF).continuous
    apply Complex.continuous_ofReal.comp
    refine h.congr fun x => ?_
    rw [← metricScaledEval_sq H Q hQ e F t x hq]
    simp only [q,v,metricScaledEval,map_add,map_mul,eval_C,add_mul,mul_assoc]
  have ht (i j : J) (c : ℂ) :
      Continuous (fun x => ((‖v x (p i) - c * v x (p j)‖^2:ℝ):ℂ)) := by
    simpa only [neg_mul,sub_eq_add_neg] using hs i j (-c)
  apply continuous_matrix
  intro i j
  have h := ((hs i j 1).sub (ht i j 1)).sub
    ((continuous_const (y := Complex.I)).mul ((hs i j Complex.I).sub (ht i j Complex.I)))
  simp only [metricLocalGram,Matrix.of_apply,metricPolarization_complex]
  simpa only [v,Pi.sub_apply,Pi.mul_apply,one_mul] using h.div_const 4

end
end Bogomolov
