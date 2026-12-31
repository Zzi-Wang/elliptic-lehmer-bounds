import Bogomolov.LocalTest
import Bogomolov.WaveApprox

/-! A continuous separating test. A quadratic cost for displacement lets
us pass to finite Fourier polynomials without a boundary regularity assumption. -/
namespace Bogomolov
open MeasureTheory ProbabilityTheory Module Metric Set
open scoped ENNReal
noncomputable section

variable {E X ι : Type*} [NormedAddCommGroup E]

def distanceTest (Z : Set E) (t : ℝ) (x : E) :=
  1 - 2*min (1:ℝ) (infDist x Z ^ 2 / t^2)

theorem distanceTest_bound (Z : Set E) (t : ℝ) (x : E) : |distanceTest Z t x| ≤ 1 := by
  have h : 0 ≤ infDist x Z ^ 2 / t^2 := by positivity
  unfold distanceTest
  rw [abs_le]
  constructor <;> linarith [min_le_left (1:ℝ) (infDist x Z ^ 2 / t^2),
    le_min zero_le_one h]

theorem distanceTest_continuous (Z : Set E) (t : ℝ) : Continuous (distanceTest Z t) := by
  have h : Continuous (fun x => infDist x Z) := continuous_infDist_pt Z
  unfold distanceTest
  fun_prop

theorem distanceTest_periodic {Z : Set E} {a : E} (per : ∀ x, a+x ∈ Z ↔ x ∈ Z)
    (t : ℝ) (x : E) : distanceTest Z t (a+x) = distanceTest Z t x := by
  have h : (fun y => a+y) '' Z = Z := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (per u).mpr hu
    · intro hy
      exact ⟨y-a,(per _).mp (by simpa using hy),by simp⟩
  have he : infDist (a+x) Z = infDist x Z := by
    simpa only [h] using infDist_image (x := x) (t := Z) (isometry_add_left a)
  rw [distanceTest,distanceTest,he]

theorem distanceTest_le_tubeTest {Z : Set E} (hne : Z.Nonempty)
    {t : ℝ} (ht : 0 < t) (x : E) : distanceTest Z t x ≤ tubeTest Z t x := by
  by_cases hx : x ∈ cthickening t Z
  · have h := (abs_le.mp (distanceTest_bound Z t x)).2
    rw [tubeTest,indicator_of_mem hx]; linarith
  · have hl : t ≤ infDist x Z := by
      by_contra! h
      obtain ⟨y,hy,hy'⟩ := (infDist_lt_iff hne).mp h
      exact hx (mem_cthickening_of_dist_le x y t Z hy hy'.le)
    have hq : 1 ≤ infDist x Z ^ 2 / t^2 :=
      (one_le_div (by positivity)).mpr (pow_le_pow_left₀ ht.le hl _)
    rw [distanceTest,min_eq_left hq,tubeTest,indicator_of_notMem hx]
    norm_num

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]

theorem distanceTest_cell {D Z : Set E} (hd : 0 < volume.real D) (hne : Z.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    cellAverage D (distanceTest Z t) ≤
      2*((volume.restrict D).real (cthickening t Z) / volume.real D)-1 := by
  have hfin : volume D ≠ ∞ := by intro h; simp [Measure.real,h] at hd
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hfin.lt_top⟩
  rw [← cellAverage_test hd]
  apply div_le_div_of_nonneg_right _ hd.le
  exact integral_mono
    (Integrable.of_bound (distanceTest_continuous Z t).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact distanceTest_bound Z t x))
    (Integrable.of_bound (tubeTest_measurable Z t).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact tubeTest_bound Z t x))
    (distanceTest_le_tubeTest hne ht)

theorem distanceTest_heat (ρ : Measure X) [IsProbabilityMeasure ρ] {p : X → E}
    (hp : Measurable p) {Z : Set E} (hz : ∀ x, p x ∈ Z)
    {g : ℕ} (dim : finrank ℝ E = 2*g) {t R : ℝ} (ht : 0 < t)
    (scale : 4*g*R^2 ≤ t^2/4) :
    1/2 ≤ heatAverage ρ p R (distanceTest Z t) := by
  let μ := ρ.prod (stdGaussian E)
  let Y := fun a : X × E => p a.1 + displacement R a.2
  have hm : Measurable Y := diffuse_measurable hp R
  have hI : Integrable (fun a => distanceTest Z t (Y a)) μ :=
    Integrable.of_bound ((distanceTest_continuous Z t).measurable.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact distanceTest_bound Z t _)
  have hi := ((displacement_integrable E R).comp_snd ρ).div_const (t^2)
  apply le_trans _ (integral_mono ((integrable_const 1).sub (hi.const_mul 2)) hI ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const 1) (hi.const_mul 2),integral_const_mul,
      integral_div,integral_fun_snd (fun z : E => ‖displacement R z‖^2),
      displacement_moment dim,integral_const]
    simp only [probReal_univ,one_smul]
    have h : 4*g*R^2 / t^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · intro a
    have he : infDist (Y a) Z ≤ ‖displacement R a.2‖ := by
      simpa only [Y,dist_eq_norm,add_sub_cancel_left] using
        (infDist_le_dist_of_mem (x := Y a) (hz a.1))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((min_le_right (1:ℝ) _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ infDist_nonneg he 2) (sq_nonneg _))) (by norm_num)) _

end
end Bogomolov
