import Bogomolov.MetricLogGram

/-! Differentiating the section Gram matrix through a smooth
archimedean change of metric. -/

open Set Filter Topology Metric Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate ComplexOrder
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) (t : ℝ)
    {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)

include hs in
theorem metricCell_exponential_derivative (c : ℝ) {f : E → ℂ} (hf : Continuous f)
    (h : Continuous F) :
    HasDerivAt (fun s : ℝ => ∫ x, Real.exp (c*s*F x) • f x ∂metricCellMeasure H e S)
      (∫ x, (c*F x) • (Real.exp (c*t*F x) • f x) ∂metricCellMeasure H e S) t := by
  let μ := metricCellMeasure H e S
  have _ := metricCellMeasure_finite H e hs
  have _ := FiniteDimensional.proper_real E
  let U := Icc (t-1) (t+1)
  let B := closure (geoCell H e)
  let G := fun s x => Real.exp (c*s*F x) • f x
  let g := fun s x => (c*F x) • G s x
  have hd (s : ℝ) (x : E) : HasDerivAt (fun t => G t x) (g s x) s := by
    refine (((((hasDerivAt_id' s).const_mul c).mul_const (F x)).exp).smul_const (f x)).congr_deriv ?_
    simp [g,G]
    ring
  have hG (s) : Continuous (G s) := by unfold G; fun_prop
  have hg : Continuous (fun p : ℝ × E => g p.1 p.2) := by unfold g G; fun_prop
  have hU : U ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (U ×ˢ B) := isCompact_Icc.prod (geoCell_bounded H e).isCompact_closure
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := G) (F' := g)
    (bound := fun _ => C) hU (Eventually.of_forall fun s => (hG s).measurable.aestronglyMeasurable)
    (metricCellMeasure_integrable H e hs (hG t))
    ((hg.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
    ((metricCellMeasure_mem H e hs).mono fun x hx s hu => hC (s,x) ⟨hu,subset_closure hx.1⟩)
    (integrable_const _) (ae_of_all μ fun x s _ => hd s x)).2

omit [Fintype J] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem metricLocalGram_weight (n : ℕ) (p : J → MvPolynomial I ℂ) (x : E) (i j : J) :
    metricLocalGram H Q e F t p n x i j =
      Real.exp (-2 * (n:ℝ) * t * F x) • metricLocalGram H Q e F 0 p n x i j := by
  have he : Real.exp (-2 * (n:ℝ)*t*F x) = Real.exp (-(n:ℝ)*t*F x)^2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he]
  simp only [metricLocalGram,Matrix.of_apply,metricScaledEval,metricPointFactor,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_pow,map_mul,Complex.conj_ofReal,mul_zero,zero_mul,
    Real.exp_zero,mul_one]
  ring

def metricSectionRate (S : Set A) (F : E → ℝ) (t : ℝ) (n : ℕ) (p : J → MvPolynomial I ℂ) :=
  Matrix.of fun i j => ∫ x, (-2 * (n:ℝ) * F x) • metricLocalGram H Q e F t p n x i j
    ∂metricCellMeasure H e S

omit [Fintype J] in
include hQ hs hF hp in
theorem metricSectionGram_deriv (i j : J) :
    HasDerivAt (fun s => metricSectionGram H Q e S F s n p i j)
      (metricSectionRate H Q e S F t n p i j) t := by
  have hc : Continuous (fun x => metricLocalGram H Q e F 0 p n x i j) :=
    (metricLocalGram_continuous H Q hQ e F 0 hp hF).matrix_elem _ _
  have hat := metricCell_exponential_derivative H e hs F t (-2*n) hc hF.continuous
  have he (s) : metricSectionGram H Q e S F s n p i j =
      ∫ x, Real.exp (-2*n*s*F x) • metricLocalGram H Q e F 0 p n x i j
        ∂metricCellMeasure H e S :=
    integral_congr_ae (ae_of_all _ fun x => metricLocalGram_weight H Q e F s n p x i j)
  simp_rw [he]
  rw [metricSectionRate,Matrix.of_apply]
  exact hat.congr_deriv (integral_congr_ae (ae_of_all _ fun x => congrArg
    ((-2*(n:ℝ)*F x) • ·) (metricLocalGram_weight H Q e F t n p x i j).symm))

include hQ hs hF hp in
theorem metricSectionRate_trace :
    (metricSectionRate H Q e S F t n p).trace =
      ((-2*(n:ℝ) * ∫ x, F x * metricBergman H Q e F t n p x
        ∂metricCellMeasure H e S : ℝ) : ℂ) := by
  let μ := metricCellMeasure H e S
  let w := fun i => geoWeightedSection H Q e F t (p i) n
  have hi (i) : Integrable (fun x => F x * w i x) μ :=
    metricCellMeasure_integrable H e hs (hF.continuous.mul
      (geoWeightedSection_smooth H Q hQ e F t (hp i) hF).continuous)
  have he (i) : metricSectionRate H Q e S F t n p i i =
      ((-2*(n:ℝ) * ∫ x, F x * w i x ∂μ : ℝ) : ℂ) := by
    rw [metricSectionRate,Matrix.of_apply,← integral_const_mul,← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only [w]
    rw [metricLocalGram_diag,metricScaledEval_sq H Q hQ e F t x (hp i),Complex.real_smul,
      ← Complex.ofReal_mul,mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,he,metricBergman,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum,Complex.ofReal_sum]

end
end Bogomolov
