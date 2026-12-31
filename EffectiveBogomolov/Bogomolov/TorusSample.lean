import Bogomolov.FlowCovariance
import Bogomolov.ContinuousTest

/-! Local analytic objects on a real Euclidean cover of a polarized complex
torus. These objects make no reference to the height bound. -/
open MeasureTheory Module Set Real
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]

structure TorusSample (E X ι κ : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] where
  periods : AddSubgroup E
  countable : Countable periods
  latticeBasis : Basis ι ℝ E
  spans : periods = (Submodule.span ℤ (Set.range latticeBasis)).toAddSubgroup
  D : Set E
  cell : IsAddFundamentalDomain periods D volume
  vol : 0 < volume.real D
  b : OrthonormalBasis ι ℝ E
  ρ : Measure X
  prob : IsProbabilityMeasure ρ
  p : X → E
  hp : Measurable p
  T : X → κ → E
  hT : ∀ k, Measurable fun x => T x k
  ortho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)
  stat : TorusStationary periods ρ p T

attribute [instance] TorusSample.prob TorusSample.countable

variable (M : TorusSample E X ι κ)

def TorusSample.gap (R : ℝ) (f : E → ℝ) :=
  heatAverage M.ρ M.p R f - cellAverage M.D f

def TorusSample.coefficient (q : ι → ℝ) (R : ℝ) (f : E → ℝ) (i j : ι) (s : ℝ) :=
  entryCov M.b M.ρ M.p M.T i j (evolve M.b q R s f)

def TorusSample.test (q : ι → ℝ) (R : ℝ) (f : E → ℝ) (i j : ι) (s : ℝ) :=
  centred M.ρ M.p (hess M.b (evolve M.b q R s f) i j)

theorem TorusSample.coeff_integrable {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    {f : E → ℝ} (hf : Trig M.periods f) (R : ℝ) (i j : ι) :
    IntegrableOn (M.coefficient q R f i j) (Ioi 0) :=
  cov_integrable M.b M.ρ M.p M.T M.hp M.hT M.ortho hq hf R i j

theorem TorusSample.integrate [DecidableEq ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hQ : MeanDiagonal M.b M.ρ M.T q)
    {f : E → ℝ} (hf : Trig M.periods f) {R : ℝ} (hR : 0 < R) :
    M.gap R f = ∑ i, ∑ j, ∫ s in Ioi (0:ℝ), M.coefficient q R f i j s :=
  flow_identity M.b M.ρ M.p M.T M.cell M.vol M.stat M.hp M.hT M.ortho hq hQ hf hR

omit [FiniteDimensional ℝ E] in
private theorem near_integral {f g : E → ℝ} {Γ : AddSubgroup E}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hg : Trig Γ g)
    {ε : ℝ} (hd : ∀ x, |g x - f x| ≤ 2*ε)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {u : Y → E} (hu : Measurable u) :
    |(∫ y, g (u y) ∂μ) - (∫ y, f (u y) ∂μ)| ≤ 2*ε*μ.real univ := by
  have hi : Integrable (fun y => f (u y)) μ :=
    Integrable.of_bound (hf.measurable.comp hu).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact hb _)
  rw [← integral_sub (hg.integrable_comp hu) hi,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact hd _)

theorem TorusSample.approx_gap {f : E → ℝ} (hf : Continuous f)
    (hp : ∀ y ∈ M.periods, ∀ x, f (y+x) = f x) (hb : ∀ x, |f x| ≤ 1)
    (R : ℝ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ g : E → ℝ, Trig M.periods g ∧ (∀ x, |g x| ≤ 1) ∧
      M.gap R f - 4*ε ≤ M.gap R g := by
  obtain ⟨g,hg,hg'⟩ := periodic_approx M.latticeBasis M.spans
    (show Continuous (fun x => (1-ε)*f x) from continuous_const.mul hf)
    (fun y hy x => by rw [hp y hy x]) he
  have hgb (x : E) : |g x| ≤ 1 := by
    have h : |(1-ε)*f x| ≤ 1-ε := by
      rw [abs_mul,abs_of_pos (by linarith : 0 < 1-ε)]
      exact mul_le_of_le_one_right (by linarith) (hb x)
    linarith [abs_sub_abs_le_abs_sub (g x) ((1-ε)*f x),hg' x]
  have hd (x : E) : |g x - f x| ≤ 2*ε := by
    have h : |(1-ε)*f x - f x| ≤ ε := by
      rw [show (1-ε)*f x - f x = -(ε*f x) by ring,abs_neg,abs_mul,abs_of_pos he]
      exact mul_le_of_le_one_right he.le (hb x)
    linarith [abs_sub_le (g x) ((1-ε)*f x) (f x),hg' x]
  have := cell_finite M.vol
  have hA : |heatAverage M.ρ M.p R g - heatAverage M.ρ M.p R f| ≤ 2*ε := by
    have h := near_integral hf hb hg hd (M.ρ.prod (ProbabilityTheory.stdGaussian E)) (diffuse_measurable M.hp R)
    rw [probReal_univ,mul_one] at h
    exact h
  have hB : |cellAverage M.D g - cellAverage M.D f| ≤ 2*ε := by
    have h := near_integral hf hb hg hd (volume.restrict M.D) (measurable_id (α := E))
    rw [measureReal_restrict_apply_univ] at h
    rw [cellAverage,cellAverage,← sub_div,abs_div,abs_of_pos M.vol,div_le_iff₀ M.vol]
    exact h
  refine ⟨g,hg,hgb,?_⟩
  unfold TorusSample.gap
  linarith [(abs_le.mp hA).1,(abs_le.mp hB).2]

end
end Bogomolov


