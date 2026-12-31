import Bogomolov.MetricCutJoint
import Bogomolov.MetricJointRegular
import Bogomolov.MetricComplexFiber
import Bogomolov.ArithPlaceOrbit

/-! The graph of iterated doubling has curvature equal to the
original curvature multiplied by the graph scale. Its metric
comparison involves exactly two copies of the original Green error. -/

open Set Module NumberField MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)

def metricOrbitAxes (k : ℕ) := metricOrbitMap k (AddMonoidHom.id A)

omit [Fintype I] [DecidableEq I] in
theorem metricOrbitAxes_coord (k : ℕ) (x : A) (w : Bool → I) :
    metricJoint P (metricOrbitAxes k) x w = orbitPair P k x (w true,w false) := by
  rw [metricJoint,Fintype.prod_bool]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem metricOrbitAxes_sections (P : A → I → ℂ) (k : ℕ) :
    sectionSet (orbitPair P k) = sectionSet (metricJoint P (metricOrbitAxes k)) := by
  ext f
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨fun b => if b then i else j,funext fun x => metricOrbitAxes_coord k x _⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(w true,w false),funext fun x => (metricOrbitAxes_coord k x w).symm⟩

omit [Fintype I] [DecidableEq I] in
theorem metricOrbitAxes_rows (P : A → I → ℂ) (k : ℕ) :
    MetricRows P (metricJoint P (metricOrbitAxes k)) := by
  intro w
  refine ⟨fun i b => if b then w true else i,fun x => P ((2^k:ℕ) • x) (w true),
    ⟨w false,by ext b; cases b <;> rfl⟩,fun x => ?_⟩
  funext i
  rw [Function.comp_apply,metricOrbitAxes_coord]
  rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

def metricOrbitLin (k : ℕ) (b : Bool) : E →ₗ[ℝ] E :=
  if b then (2^k:ℕ) • LinearMap.id else LinearMap.id

omit [FiniteDimensional ℝ E] in
theorem metricOrbitLin_inner (k : ℕ) (x y : E) :
    (∑ b : Bool, ⟪metricOrbitLin k b x,metricOrbitLin k b y⟫) =
      graphScale k * ⟪x,(1 : Module.End ℝ E) y⟫ := by
  rw [Fintype.sum_bool]
  change ⟪(2^k:ℕ) • x,(2^k:ℕ) • y⟫ + ⟪x,y⟫ = graphScale k * ⟪x,y⟫
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,graphScale]
  push_cast
  rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  ring

omit [FiniteDimensional ℝ E] in
theorem metricOrbitLin_uniform (k : ℕ) (b : Bool) (x : E) :
    geoUniform H e (metricOrbitLin k b x) = metricOrbitAxes k b (geoUniform H e x) := by
  cases b
  · rfl
  · exact map_nsmul _ _ _

variable [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)

include hQ he in
theorem metricOrbit_cutModel (k : ℕ) :
    GeoCutModel H e (orbitPair P k) 1 k
      ((Fintype.card Bool:ℝ) * (Real.log (Q.factor complexValue)/3)) := by
  have hr (b : Bool) : ∃ n, RegularSeries P (P ∘ metricOrbitAxes k b) n := by
    cases b
    · exact ⟨1,RegularSeries.refl P⟩
    · exact ⟨_,H.regular_multiple k⟩
  exact (metricJoint_cutModel H H e e _ Q hQ he _ (metricOrbitLin_uniform H e k)
    hr (metricOrbitAxes_rows P k) (metricOrbitLin_inner k)).sectionSet_eq
    (metricOrbitAxes_sections P k)

end
end Bogomolov
