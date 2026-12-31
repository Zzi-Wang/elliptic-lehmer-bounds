import Bogomolov.MetricHilbertLimit
import Bogomolov.ArithGaugeDet

/-! The actual weighted supremum gauge on finite-dimensional spaces
of sections of the complex fiber. This uses all period representatives
of the curve, including its singular points. -/

open Set Filter Topology Metric Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    (t : ℝ) {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)
    (hi : MetricSectionIndependent P S p)

def metricSectionSup (S : Set A) (F : E → ℝ) (t : ℝ) (n : ℕ) (s : MvPolynomial I ℂ) :=
  sSup ((fun x => ‖metricScaledEval H Q e F t n x s‖) '' geoPeriodicLift H e S)

include hQ hF hper in
theorem metricScaledEval_bdd {s : MvPolynomial I ℂ} (hs' : s.IsHomogeneous n) :
    BddAbove ((fun x => ‖metricScaledEval H Q e F t n x s‖) '' geoPeriodicLift H e S) := by
  have _ := FiniteDimensional.proper_real E
  let f := fun x => ‖metricScaledEval H Q e F t n x s‖
  have he (x) : Real.sqrt (geoWeightedSection H Q e F t s n x) = f x := by
    rw [← metricScaledEval_sq H Q hQ e F t x hs',Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous f := (geoWeightedSection_smooth H Q hQ e F t hs' hF).continuous.sqrt.congr he
  obtain ⟨C,hC⟩ := (geoCell_bounded H e).isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C,?_⟩
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨g,hg,_⟩ := geoCell_unique H e x
  have h : f x = f (g.val+x) := by
    rw [← he,← he,geoWeightedSection_periodic H Q e F t s n hper _ g.prop]
  exact h.trans_le ((Real.le_norm_self _).trans (hC _ (subset_closure hg)))

include hQ hF hper in
theorem metricSectionSup_le_point {s : MvPolynomial I ℂ} (hs' : s.IsHomogeneous n)
    {x : E} (hx : x ∈ geoPeriodicLift H e S) :
    ‖metricScaledEval H Q e F t n x s‖ ≤ metricSectionSup H Q e S F t n s :=
  le_csSup (metricScaledEval_bdd H Q hQ e F hF hper t hs') (mem_image_of_mem _ hx)

omit [FiniteDimensional ℝ E] in
include hs in
theorem metricSectionSup_upper {s : MvPolynomial I ℂ} {C : ℝ}
    (h : ∀ x ∈ geoPeriodicLift H e S, ‖metricScaledEval H Q e F t n x s‖ ≤ C) :
    metricSectionSup H Q e S F t n s ≤ C := by
  obtain ⟨a,ha⟩ := hs.integral.1
  obtain ⟨x,rfl⟩ := geoUniform_surjective H e a
  refine csSup_le ⟨_,mem_image_of_mem _ (show x ∈ geoPeriodicLift H e S from ha)⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

include hQ hs hF hper in
theorem metricSectionSup_nonneg {s : MvPolynomial I ℂ} (hs' : s.IsHomogeneous n) :
    0 ≤ metricSectionSup H Q e S F t n s := by
  obtain ⟨a,ha⟩ := hs.integral.1
  obtain ⟨x,rfl⟩ := geoUniform_surjective H e a
  exact (norm_nonneg _).trans (metricSectionSup_le_point H Q hQ e F hF hper t hs' (x := x) ha)

omit [FiniteDimensional ℝ E] in
theorem metricScaledEval_smul (s : MvPolynomial I ℂ) (c : ℂ) (n : ℕ) (x : E) :
    metricScaledEval H Q e F t n x (c • s) = c * metricScaledEval H Q e F t n x s := by
  rw [metricScaledEval,metricScaledEval,smul_eq_C_mul,map_mul,eval_C,mul_assoc]

include hQ hs hF hper in
theorem metricSectionSup_scale {s : MvPolynomial I ℂ} (hs' : s.IsHomogeneous n) (c : ℂ) :
    metricSectionSup H Q e S F t n (c • s) = ‖c‖ * metricSectionSup H Q e S F t n s := by
  have hc : (c • s).IsHomogeneous n := by rw [smul_eq_C_mul]; exact hs'.C_mul _
  refine le_antisymm (metricSectionSup_upper H Q e hs F t (fun x hx => ?_)) ?_
  · rw [metricScaledEval_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left (metricSectionSup_le_point H Q hQ e F hF hper t hs' hx)
      (norm_nonneg _)
  · by_cases h : c = 0
    · rw [h,norm_zero,zero_mul]
      exact metricSectionSup_nonneg H Q hQ e hs F hF hper t (h ▸ hc)
    apply (le_div_iff₀' (norm_pos_iff.mpr h)).mp
    apply metricSectionSup_upper H Q e hs F t
    intro x hx
    rw [le_div_iff₀' (norm_pos_iff.mpr h),← norm_mul,← metricScaledEval_smul]
    exact metricSectionSup_le_point H Q hQ e F hF hper t hc hx

include hQ hs hF hper in
theorem metricSectionSup_triangle {s q : MvPolynomial I ℂ}
    (hs' : s.IsHomogeneous n) (hq : q.IsHomogeneous n) :
    metricSectionSup H Q e S F t n (s+q) ≤
      metricSectionSup H Q e S F t n s + metricSectionSup H Q e S F t n q := by
  apply metricSectionSup_upper H Q e hs F t
  intro x hx
  have he : metricScaledEval H Q e F t n x (s+q) =
      metricScaledEval H Q e F t n x s + metricScaledEval H Q e F t n x q := by
    simp only [metricScaledEval,map_add,add_mul]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (metricSectionSup_le_point H Q hQ e F hF hper t hs' hx)
    (metricSectionSup_le_point H Q hQ e F hF hper t hq hx))

def metricSectionGauge (hQ : Q.represents P) (hs : IntegralProper P S)
    (hF : ContDiff ℝ 2 F) (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    (hp : ∀ j, (p j).IsHomogeneous n) (hi : MetricSectionIndependent P S p) :
    ComplexGauge J where
  size z := metricSectionSup H Q e S F t n (metricCoefSum p z)
  nonneg z := metricSectionSup_nonneg H Q hQ e hs F hF hper t (metricCoefSum_homogeneous hp z)
  positive z hz := by
    obtain ⟨a,ha,he⟩ := hi z hz
    obtain ⟨x,rfl⟩ := geoUniform_surjective H e a
    have h₀ := metricPointFactor_pos H Q e F t n x
    exact lt_of_lt_of_le (norm_pos_iff.mpr (mul_ne_zero he (Complex.ofReal_ne_zero.mpr h₀.ne')))
      (metricSectionSup_le_point H Q hQ e F hF hper t (metricCoefSum_homogeneous hp z)
        (x := x) ha)
  scale c z := by
    have h : metricCoefSum p (c • z) = c • metricCoefSum p z := by
      simp only [metricCoefSum,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]
    rw [h]
    exact metricSectionSup_scale H Q hQ e hs F hF hper t (metricCoefSum_homogeneous hp z) c
  triangle z w := by
    have h : metricCoefSum p (z+w) = metricCoefSum p z + metricCoefSum p w := by
      simp only [metricCoefSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [h]
    exact metricSectionSup_triangle H Q hQ e hs F hF hper t
      (metricCoefSum_homogeneous hp z) (metricCoefSum_homogeneous hp w)

end
end Bogomolov
