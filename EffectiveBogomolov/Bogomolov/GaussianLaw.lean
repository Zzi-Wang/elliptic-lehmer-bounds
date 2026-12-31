import Bogomolov.Heat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual heat displacement at time R² on the Euclidean universal cover.
Periodic tests are evaluated before projection to a fundamental domain. -/
open MeasureTheory ProbabilityTheory Module Metric
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_second (u : E) :
    (∫ z, ⟪u,z⟫ ^ 2 ∂stdGaussian E) = ‖u‖^2 := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u u
  rw [covarianceBilin_stdGaussian] at h
  simpa only [id_eq,integral_id_stdGaussian,sub_zero,innerSL_apply_apply ℝ,
    real_inner_self_eq_norm_sq,← sq] using h.symm

variable (E) in
theorem gaussian_norm_integral :
    (∫ z, ‖z‖^2 ∂stdGaussian E) = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hi (i : Fin (finrank ℝ E)) :
      Integrable (fun z => ⟪b i,z⟫^2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ (b i))).integrable_sq
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [gaussian_second,b.norm_eq_one]

def displacement (R : ℝ) (z : E) := (Real.sqrt 2 * R) • z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem displacement_sq (R : ℝ) (z : E) :
    ‖displacement R z‖^2 = (2*R^2) * ‖z‖^2 := by
  unfold displacement
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by norm_num)]

variable (E) in
theorem displacement_integrable (R : ℝ) :
    Integrable (fun z => ‖displacement R z‖^2) (stdGaussian E) := by
  simp_rw [displacement_sq]
  exact (IsGaussian.memLp_two_id.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _

theorem displacement_moment {g : ℕ} (dim : finrank ℝ E = 2*g) (R : ℝ) :
    (∫ z, ‖displacement R z‖^2 ∂stdGaussian E) = 4*g*R^2 := by
  simp_rw [displacement_sq]
  rw [integral_const_mul,gaussian_norm_integral,dim]
  push_cast
  ring

variable {X : Type*} [MeasurableSpace X]

def diffuse (ρ : Measure X) (p : X → E) (R : ℝ) : Measure E :=
  (ρ.prod (stdGaussian E)).map (fun a => p a.1 + displacement R a.2)

theorem diffuse_measurable {p : X → E} (hp : Measurable p) (R : ℝ) :
    Measurable (fun a : X × E => p a.1 + displacement R a.2) := by
  unfold displacement
  fun_prop

theorem diffuse_probability (ρ : Measure X) [IsProbabilityMeasure ρ]
    {p : X → E} (hp : Measurable p) (R : ℝ) : IsProbabilityMeasure (diffuse ρ p R) :=
  ⟨by rw [diffuse,Measure.map_apply (diffuse_measurable hp R) MeasurableSet.univ]; simp⟩

theorem diffuse_concentration (ρ : Measure X) [IsProbabilityMeasure ρ]
    {p : X → E} (hp : Measurable p) {Z : Set E} (hz : ∀ x, p x ∈ Z)
    {g : ℕ} (dim : finrank ℝ E = 2*g) {t R : ℝ} (ht : 0 < t)
    (scale : 4*g*R^2 ≤ t^2/4) :
    3/4 ≤ (diffuse ρ p R).real (cthickening t Z) := by
  let f := fun a : X × E => p a.1 + displacement R a.2
  have hf : Measurable f := diffuse_measurable hp R
  have hm : MeasurableSet (cthickening t Z) := isClosed_cthickening.measurableSet
  rw [diffuse,Measure.real,Measure.map_apply hf hm]
  refine concentration (ρ.prod (stdGaussian E)) (f ⁻¹' cthickening t Z)
    (hf hm) (fun a => ‖displacement R a.2‖^2) ((displacement_integrable E R).comp_snd ρ)
    (fun _ => sq_nonneg _) (t^2) (by positivity) ?_ ?_
  · intro a ha
    apply mem_cthickening_of_dist_le (f a) (p a.1) t Z (hz a.1)
    simp only [f,dist_eq_norm,add_sub_cancel_left]
    exact le_of_sq_le_sq ha ht.le
  · rw [integral_fun_snd (fun z : E => ‖displacement R z‖^2),probReal_univ,one_smul,
      displacement_moment dim]
    exact scale

end
end Bogomolov
