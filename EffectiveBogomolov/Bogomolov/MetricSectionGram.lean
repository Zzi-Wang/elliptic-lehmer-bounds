import Bogomolov.MetricBergmanLimit
import Mathlib.Analysis.Matrix.PosDef

/-! The Hilbert metric on the span of any finite system of sections.
Its local matrix entries are integrated in real orthonormal coordinates
for the canonical metric of the underlying abelian variety. -/

open Set Filter Topology Metric Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate ComplexOrder
namespace Bogomolov
noncomputable section

def MetricSectionIndependent {I J A : Type*} [Fintype J]
    (P : A → I → ℂ) (S : Set A) (p : J → MvPolynomial I ℂ) : Prop :=
  ∀ z : J → ℂ, z ≠ 0 → ∃ x ∈ S, eval (P x) (metricCoefSum p z) ≠ 0

variable {I J A E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) (t : ℝ)
    {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)

def metricSectionGram (S : Set A) (F : E → ℝ) (t : ℝ) (n : ℕ) (p : J → MvPolynomial I ℂ) :=
  Matrix.of fun i j => ∫ x, metricLocalGram H Q e F t p n x i j ∂metricCellMeasure H e S

omit [Fintype J] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metricLocalGram_diag (p : J → MvPolynomial I ℂ) (n : ℕ) (x : E) (i : J) :
    metricLocalGram H Q e F t p n x i i =
      ((‖metricScaledEval H Q e F t n x (p i)‖^2:ℝ):ℂ) := by
  rw [metricLocalGram,Matrix.of_apply,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metricLocalGram_pair (p : J → MvPolynomial I ℂ) (n : ℕ) (x : E) (z w : J → ℂ) :
    (star z) ⬝ᵥ (metricLocalGram H Q e F t p n x) *ᵥ w =
      conj (metricScaledEval H Q e F t n x (metricCoefSum p z)) *
      metricScaledEval H Q e F t n x (metricCoefSum p w) := by
  simp only [dotProduct,mulVec,metricLocalGram,Matrix.of_apply,Pi.star_apply,
    metricScaledEval_sum,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def]
  ring

omit [Fintype J] in
include hQ hs hF hp in
theorem metricLocalGram_integrable (i j : J) :
    Integrable (fun x => metricLocalGram H Q e F t p n x i j) (metricCellMeasure H e S) := by
  have hc : Continuous (fun x => metricLocalGram H Q e F t p n x i j) :=
    (metricLocalGram_continuous H Q hQ e F t hp hF).matrix_elem _ _
  exact metricCellMeasure_integrable H e hs hc

include hQ hs hF hp in
theorem metricSectionGram_pair (z w : J → ℂ) :
    (star z) ⬝ᵥ (metricSectionGram H Q e S F t n p) *ᵥ w =
      ∫ x, conj (metricScaledEval H Q e F t n x (metricCoefSum p z)) *
        metricScaledEval H Q e F t n x (metricCoefSum p w) ∂metricCellMeasure H e S := by
  have hi := metricLocalGram_integrable H Q hQ e hs F hF t hp
  simp_rw [← metricLocalGram_pair H Q e F t p n]
  simp only [dotProduct,mulVec,metricSectionGram,Matrix.of_apply,Finset.mul_sum]
  have h (i j) : Integrable (fun x => star z i * (metricLocalGram H Q e F t p n x i j * w j))
      (metricCellMeasure H e S) := ((hi i j).mul_const _).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,integral_mul_const]

include hQ hs hF hp in
theorem metricSectionGram_sq (z : J → ℂ) :
    (star z) ⬝ᵥ (metricSectionGram H Q e S F t n p) *ᵥ z =
      ((∫ x, geoWeightedSection H Q e F t (metricCoefSum p z) n x
        ∂metricCellMeasure H e S : ℝ) : ℂ) := by
  rw [metricSectionGram_pair H Q hQ e hs F hF t hp,← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← metricScaledEval_sq H Q hQ e F t x (metricCoefSum_homogeneous hp z),
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]

include hs in
theorem metricCellMeasure_integral_pos {w : E → ℝ} (hw : Continuous w)
    (hp : ∀ z, 0 ≤ w z) (ht : ∀ g ∈ geoPeriods H e, ∀ x, w (g+x) = w x)
    {x : E} (hx : x ∈ geoPeriodicLift H e S) (h : 0 < w x) :
    0 < ∫ y, w y ∂metricCellMeasure H e S := by
  obtain ⟨r,hr,hb⟩ := geoUniform_injective_radius H e
  have _ := geoCycle_finite_compacts H e hs
  have _ := FiniteDimensional.proper_real E
  have _ : VAddInvariantMeasure (geoUniform H e).ker E (geoCycleMeasure H e S) :=
    geoCycle_periodic H e S
  have _ : DiscreteTopology (geoUniform H e).ker := geoPeriods_discrete H e
  have _ : Countable (geoUniform H e).ker := geoPeriods_countable H e
  have hi : IntegrableOn w (ball x r) (geoCycleMeasure H e S) :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine lt_of_lt_of_le ?_ (geo_period_ball (geoUniform H e) (geoCycle_cell H e S)
    (geoCell_bounded H e) (hb x) hw hp ht)
  rw [integral_pos_iff_support_of_nonneg (fun _ => hp _) hi,
    Measure.restrict_apply' measurableSet_ball]
  exact geoCycle_support H e hs hx (inter_mem
    (hw.continuousAt.eventually_ne h.ne') (ball_mem_nhds x hr))

include hQ hs hF hper hp in
theorem metricSectionGram_posDef (h : MetricSectionIndependent P S p) :
    (metricSectionGram H Q e S F t n p).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec_of_complex.mpr fun z hz => ?_
  rw [metricSectionGram_sq H Q hQ e hs F hF t hp,Complex.zero_lt_real]
  obtain ⟨a,ha,hz'⟩ := h z hz
  obtain ⟨x,rfl⟩ := geoUniform_surjective H e a
  have hs' := metricCoefSum_homogeneous hp z
  have hn := geo_section_nonzero H Q hQ hs' (a := e.symm x) hz'
  exact metricCellMeasure_integral_pos H e hs
    (geoWeightedSection_smooth H Q hQ e F t hs' hF).continuous (fun _ => sq_nonneg _)
    (geoWeightedSection_periodic H Q e F t _ n hper) (x := x) ha
    (pow_pos (mul_pos hn (Real.exp_pos _)) _)

end
end Bogomolov
