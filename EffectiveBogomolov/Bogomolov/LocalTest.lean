import Bogomolov.BallMonotonicity
import Bogomolov.GaussianLaw
import Bogomolov.Obstruction

/-! On the Euclidean cover the test is periodic and the Gaussian is the
actual standard Gaussian scaled by √2 R. Its two expectations differ by
at least one at the obstruction scale. -/
namespace Bogomolov
open MeasureTheory Metric Set Module ProbabilityTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tubeTest (Z : Set E) (t : ℝ) (x : E) :=
  (cthickening t Z).indicator (fun _ => (2:ℝ)) x - 1

omit [InnerProductSpace ℝ E] in
theorem tubeTest_bound (Z : Set E) (t : ℝ) (x : E) : |tubeTest Z t x| ≤ 1 := by
  by_cases h : x ∈ cthickening t Z <;> norm_num [tubeTest,h]

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
theorem tubeTest_measurable (Z : Set E) (t : ℝ) : Measurable (tubeTest Z t) :=
  (measurable_const.indicator isClosed_cthickening.measurableSet).sub measurable_const

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem tubeTest_integral (μ : Measure E) [IsFiniteMeasure μ] (Z : Set E) (t : ℝ)
    [OpensMeasurableSpace E] :
    (∫ x, tubeTest Z t x ∂μ) = 2*μ.real (cthickening t Z) - μ.real univ := by
  unfold tubeTest
  rw [integral_sub ((integrable_const _).indicator isClosed_cthickening.measurableSet)
      (integrable_const _),integral_indicator_const _ isClosed_cthickening.measurableSet,
      integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tubeTest_periodic {Z : Set E} (hZ : IsClosed Z) {a : E}
    (per : ∀ x, a+x ∈ Z ↔ x ∈ Z) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    tubeTest Z t (a+x) = tubeTest Z t x := by
  have h : a+x ∈ cthickening t Z ↔ x ∈ cthickening t Z := by
    rw [hZ.cthickening_eq_biUnion_closedBall ht]
    simp only [mem_iUnion,mem_closedBall]
    constructor
    · rintro ⟨z,hz,hxz⟩
      refine ⟨z-a,(per _).mp (by simpa using hz),?_⟩
      rw [← dist_add_left a x (z-a)]
      simpa using hxz
    · rintro ⟨z,hz,hxz⟩
      exact ⟨a+z,(per z).mpr hz,by simpa using hxz⟩
  simp [tubeTest,indicator,h]

def cellAverage (D : Set E) (f : E → ℝ) :=
  (∫ x in D, f x ∂volume) / volume.real D

variable {X : Type*} [MeasurableSpace X]

def heatAverage (ρ : Measure X) (p : X → E) (R : ℝ) (f : E → ℝ) :=
  ∫ a : X × E, f (p a.1 + displacement R a.2) ∂ρ.prod (stdGaussian E)

theorem heatAverage_test (ρ : Measure X) [IsProbabilityMeasure ρ] {p : X → E}
    (hp : Measurable p) (Z : Set E) (t R : ℝ) :
    heatAverage ρ p R (tubeTest Z t) =
      2*(diffuse ρ p R).real (cthickening t Z) - 1 := by
  have := diffuse_probability ρ hp R
  have h := tubeTest_integral (diffuse ρ p R) Z t
  rw [probReal_univ] at h
  rw [← h,diffuse,integral_map (diffuse_measurable hp R).aemeasurable
    (tubeTest_measurable Z t).aestronglyMeasurable]
  rfl

theorem cellAverage_test {D : Set E} (hvol : 0 < volume.real D) (Z : Set E) (t : ℝ) :
    cellAverage D (tubeTest Z t) =
      2*((volume.restrict D).real (cthickening t Z) / volume.real D)-1 := by
  have hfin : volume D ≠ ∞ := by
    intro h
    simp [Measure.real,h] at hvol
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hfin.lt_top⟩
  rw [cellAverage,tubeTest_integral,measureReal_restrict_apply_univ]
  field_simp

variable [Nontrivial E] {Γ : AddSubgroup E} [Countable Γ] {D : Set E}
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] [VAddInvariantMeasure Γ E σ]

theorem stationary_test_gap (hD : IsAddFundamentalDomain Γ D volume)
    (hσ : IsAddFundamentalDomain Γ D σ) (hfin : σ D ≠ ∞) (hvol : 0 < volume.real D)
    {g d a : ℕ} (dim : finrank ℝ E = 2*g) (hg : 0 < g) (hd : g = d+a) (ha : 1 ≤ a)
    {T : E → Fin (2*d) → E} (hst : Stationary σ T)
    {Z : Set E} (hZ : IsClosed Z) (hreg : Z ⊆ closure {z | RegularDensity σ d z})
    (ρ : Measure X) [IsProbabilityMeasure ρ] {p : X → E} (hp : Measurable p)
    (inc : ∀ x, p x ∈ Z) {δ t R : ℝ} (hδ : 0 < δ)
    (deg : d.factorial * σ.real D / (g.factorial * volume.real D) = δ^a)
    (ht : 0 < t) (scale : t^2 = (1/δ)/(36*Real.pi*(g:ℝ)^2))
    (time : R^2 = t^2/(16*g)) :
    1 ≤ heatAverage ρ p R (tubeTest Z t) - cellAverage D (tubeTest Z t) := by
  have hg' : 0 < (g:ℝ) := by positivity
  have hq := periodic_tube_volume hD hσ hfin dim hg hd ht hZ
    (fun _ hz => hst.ball_lower (hreg hz) (by positivity)) hvol
  rw [deg,scale] at hq
  have hb := hq.trans (tube_small ha hg' hδ)
  have hc := diffuse_concentration ρ hp inc dim ht
    (R := R) (by rw [time]; exact le_of_eq (by field_simp; norm_num))
  rw [heatAverage_test ρ hp,cellAverage_test hvol]
  linarith
end
end Bogomolov
