import Bogomolov.MetricFiberImage

/-! Comparing unit determinant volumes with the original local
Plücker determinant. The cost is the uniform Green-function error
times the section degree and the rank. -/

open Set Filter Module MeasureTheory MvPolynomial Matrix
namespace Bogomolov
noncomputable section

variable {J I K : Type*} [Field K] [Fintype J] [Fintype I] [DecidableEq J]

theorem metricGauge_column_bound (v : K →+* ℂ) {A : J → I → K} (ha : minors A ≠ 0)
    (N : ComplexGauge J) {B : ℝ}
    (h : ∀ i, N.size (v ∘ coefficientColumn A i) ≤ Real.exp B) :
    -(Fintype.card J:ℝ)*B ≤ N.logDet - archChartLog v A := by
  obtain ⟨b,_,hb,_,_⟩ := archChartDet_column v ha
  let Z := Matrix.of (fun i j => v (A i (b j)))
  have hz : ‖Z.det‖ = archChartDet v A := (congrArg norm (arch_minor_map v A b)).trans hb
  let c := (Real.exp (-B):ℂ)
  have hc : ‖c‖ = Real.exp (-B) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have hcol : N.unitColumns (c • Z) := by
    intro j
    change N.size (c • (v ∘ coefficientColumn A (b j))) ≤ 1
    rw [N.scale,hc,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact h _
  have hd := N.det_le hcol
  rw [Matrix.det_smul,norm_mul,norm_pow,hc,hz] at hd
  have hp := archChartDet_pos v ha
  have hl := Real.log_le_log (mul_pos (pow_pos (Real.exp_pos _) _) hp) hd
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_exp] at hl
  rw [archChartLog,ComplexGauge.logDet]
  linarith

variable {A E : Type*} [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}
    (F : E → ℝ) (t : ℝ) {n : ℕ}

omit [DecidableEq I] in
include hQ in
theorem metricGreen_error (x : A) :
    |Q.green complexValue (P x) - coordLog complexValue (P x)| ≤
      Real.log (Q.factor complexValue)/3 := by
  have h := Q.green_error complexValue (Q.valid_of_represents hQ x) 0
  simpa only [QuarticLift.stage,pow_zero,one_mul,mul_one,Function.iterate_zero_apply,
    abs_sub_comm] using h

omit [FiniteDimensional ℝ E] in
theorem metricPointFactor_exp (n : ℕ) (x : E) :
    metricPointFactor H Q e F t n x =
      Real.exp (-(n:ℝ) * (Q.green complexValue (P (geoUniform H e x)) + t * F x)) := by
  rw [metricPointFactor,QuarticLift.weight,← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  ring

omit [FiniteDimensional ℝ E] in
theorem metricScaledEval_point (n : ℕ) (x : E) (s : MvPolynomial I ℂ) :
    ‖eval (P (geoUniform H e x)) s‖ =
      ‖metricScaledEval H Q e F t n x s‖ *
        Real.exp ((n:ℝ) * (Q.green complexValue (P (geoUniform H e x)) + t * F x)) := by
  rw [metricScaledEval,norm_mul,Complex.norm_of_nonneg (metricPointFactor_pos _ _ _ _ _ _ _).le,
    metricPointFactor_exp,mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]

variable {C : ℝ}

omit [FiniteDimensional ℝ E] in
theorem metricScaledEval_arch {s : MvPolynomial I ℂ} {x : E} {a : ℝ}
    (h : ‖metricScaledEval H Q e F t n x s‖ ≤ Real.exp (-a))
    (hg : Q.green complexValue (P (geoUniform H e x)) -
      coordLog complexValue (P (geoUniform H e x)) ≤ C) :
    ‖eval (P (geoUniform H e x)) s‖ ≤
      Real.exp (-a+n*C+n*t*F x) * coordNorm complexValue (P (geoUniform H e x))^n := by
  have hp := coordNorm_pos complexValue (H.nonzero (geoUniform H e x))
  rw [metricScaledEval_point H Q e F t n x]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  have he := congrArg (fun x : ℝ => x ^ n) (Real.exp_log hp)
  rw [← Real.exp_add,← he,← Real.exp_natCast_mul,
    ← Real.exp_add,Real.exp_le_exp]
  unfold coordLog at hg
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)]

omit [FiniteDimensional ℝ E] in
theorem metricScaledEval_original {s : MvPolynomial I ℂ} {x : E}
    (h : ‖eval (P (geoUniform H e x)) s‖ ≤ coordNorm complexValue (P (geoUniform H e x))^n)
    (hg : coordLog complexValue (P (geoUniform H e x)) -
      Q.green complexValue (P (geoUniform H e x)) ≤ C) :
    ‖metricScaledEval H Q e F 0 n x s‖ ≤ Real.exp (n*C) := by
  have hp := coordNorm_pos complexValue (H.nonzero (geoUniform H e x))
  rw [metricScaledEval,norm_mul,
    Complex.norm_of_nonneg (metricPointFactor_pos H Q e F 0 n x).le]
  apply (mul_le_mul_of_nonneg_right h (metricPointFactor_pos H Q e F 0 n x).le).trans
  rw [metricPointFactor_exp,zero_mul,add_zero]
  have he := congrArg (fun x : ℝ => x ^ n) (Real.exp_log hp)
  rw [← he,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  unfold coordLog at hg
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)]

variable {X L : Type*} [Field L] {R : X → I → L} {τ : L →+* ℂ} {σ : K →+* L}
    (B : SeriesChart (seriesPower R n) σ) (h : MetricFiberImage R τ P S)
    (hs : IntegralProper P S) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)

def SeriesChart.metricGauge (hQ : Q.represents P) (h : MetricFiberImage R τ P S)
    (hs : IntegralProper P S) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) :=
  metricSectionGauge H Q e F t hQ hs hF hper (B.metricLift_homogeneous τ)
    (B.metricLift_independent_of_image h)

theorem SeriesChart.metricGauge_point {a : ℝ} (z : Fin (arithRank (seriesPower R n)) → ℂ)
    (hz : (B.metricGauge H Q e F t hQ h hs hF hper).size z ≤ Real.exp (-a))
    {x : E} (hx : x ∈ geoPeriodicLift H e S)
    (hg : Q.green complexValue (P (geoUniform H e x)) -
      coordLog complexValue (P (geoUniform H e x)) ≤ C) :
    ‖eval (P (geoUniform H e x)) (metricCoefSum (B.metricLift τ) z)‖ ≤
      Real.exp (-a+n*C+n*t*F x) * coordNorm complexValue (P (geoUniform H e x))^n :=
  metricScaledEval_arch H Q e F t ((metricSectionSup_le_point H Q hQ e F hF hper t
    (metricCoefSum_homogeneous (B.metricLift_homogeneous τ) z) hx).trans hz) hg

theorem SeriesChart.metricGauge_baseline
    (hg : ∀ x ∈ S, coordLog complexValue (P x) - Q.green complexValue (P x) ≤ C) :
    -(n:ℝ) * powerRank R n * C ≤ (B.metricGauge H Q e F 0 hQ h hs hF hper).logDet -
      archChartLog (τ.comp σ) B.table := by
  rw [neg_mul,mul_comm (n:ℝ),← neg_mul,mul_assoc]
  apply le_trans _ (metricGauge_column_bound (τ.comp σ) B.minors_ne
    (B.metricGauge H Q e F 0 hQ h hs hF hper) (B := n*C) ?_)
  · rw [Fintype.card_fin]; exact le_rfl
  · intro j
    apply metricSectionSup_upper H Q e hs F 0
    intro x hx
    apply metricScaledEval_original H Q e F _ (hg _ hx)
    rw [B.metricLift_column τ (h.cone _ hx),← coordNorm_veronese]
    exact Finite.le_ciSup_of_le j le_rfl

end
end Bogomolov
