import Bogomolov.MetricSectionGauge

/-! Quantitative comparison of the sup determinant and the Hilbert
determinant. The estimates are uniform over changes of section basis. -/

open Set Filter Topology Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate ComplexOrder
namespace Bogomolov
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem metric_det_entry_bound {Z : Matrix J J ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖Z i j‖ ≤ B) :
    ‖Z.det‖ ≤ (((Fintype.card J:ℝ)+1) * B)^Fintype.card J := by
  let r := Fintype.card J
  rw [det_apply',mul_pow]
  refine le_trans (norm_sum_le_of_le _ (n := fun _ => B^r) (fun σ _ => ?_)) ?_
  · rw [norm_mul,Complex.norm_intCast]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
    rw [hs,one_mul,norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by simp [r])
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]
    have hr : (r.factorial:ℝ) ≤ ((r:ℝ)+1)^r := by
      have h₀ : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
      exact h₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
    exact mul_le_mul_of_nonneg_right hr (pow_nonneg hB _)

theorem metricLogGram_one : metricLogGram (1 : Matrix J J ℂ) = 0 := by
  simp [metricLogGram]

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S) (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    (t : ℝ) {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)
    (hi : MetricSectionIndependent P S p)

omit [DecidableEq J] in
theorem metric_unit_entry {Z : Matrix J J ℂ}
    (hZ : (metricSectionGauge H Q e F t hQ hs hF hper hp hi).unitColumns Z) (i j : J) :
    ‖metricSectionGram H Q e S F t n (metricChangeSections p Z) i j‖ ≤
      (metricCellMeasure H e S).real univ := by
  have _ := metricCellMeasure_finite H e hs
  have h (k : J) {x} (hx : x ∈ geoPeriodicLift H e S) :
      ‖metricScaledEval H Q e F t n x (metricChangeSections p Z k)‖ ≤ 1 :=
    (metricSectionSup_le_point H Q hQ e F hF hper t
      (metricCoefSum_homogeneous hp (Z.col k)) hx).trans (hZ k)
  rw [metricSectionGram,Matrix.of_apply]
  have hh : (∫ _ : E, (1:ℝ) ∂metricCellMeasure H e S) = (metricCellMeasure H e S).real univ := by
    rw [integral_const,smul_eq_mul,mul_one]
  refine le_trans (norm_integral_le_of_norm_le (integrable_const _) ?_) hh.le
  filter_upwards [metricCellMeasure_mem H e hs] with x hx
  rw [metricLocalGram,Matrix.of_apply,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i hx.2)).trans (h j hx.2)

theorem metricGauge_upper :
    (metricSectionGauge H Q e F t hQ hs hF hper hp hi).logDet -
      metricLogGram (metricSectionGram H Q e S F t n p) ≤
      (Fintype.card J:ℝ) / 2 *
        Real.log (((Fintype.card J:ℝ)+1) * ((metricCellMeasure H e S).real univ + 1)) := by
  let N := metricSectionGauge H Q e F t hQ hs hF hper hp hi
  let G := metricSectionGram H Q e S F t n p
  let B := ((Fintype.card J:ℝ)+1) * ((metricCellMeasure H e S).real univ + 1)
  have hB : 0 < B := by unfold B; positivity
  have hG := metricSectionGram_posDef H Q hQ e hs F hF hper t hp hi
  obtain ⟨Z,hZ,hz⟩ := N.unitDet_exists
  have h₀ : Z.det ≠ 0 := norm_pos_iff.mp (hz.trans_gt N.unitDet_pos)
  have h : (Zᴴ * G * Z).det.re ≤ B^Fintype.card J := by
    refine le_trans (Complex.re_le_norm _) (metric_det_entry_bound (by positivity) ?_)
    intro i j
    unfold G
    rw [← metricSectionGram_change H Q hQ e hs F hF t hp Z]
    exact (metric_unit_entry H Q hQ e hs F hF hper t hp hi hZ i j).trans (by linarith)
  have hg' : 0 < (Zᴴ * G * Z).det.re := by
    rw [det_mul,det_mul,det_conjTranspose,Complex.star_def,
      mul_right_comm,mul_comm (conj Z.det),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr h₀) _) (Complex.pos_iff.mp hG.det_pos).1
  have hl := Real.log_le_log hg' h
  rw [Real.log_pow] at hl
  have he : metricLogGram (Zᴴ * G * Z) = metricLogGram G - N.logDet := by
    rw [metricLogGram_change hG h₀,hz]; rfl
  change N.logDet - metricLogGram G ≤ (Fintype.card J:ℝ)/2 * Real.log B
  rw [metricLogGram] at he
  linarith

theorem metricGauge_lower {C : ℝ} (hC : 0 < C)
    (hb : ∀ s : MvPolynomial I ℂ, s.IsHomogeneous n →
      ∀ x ∈ geoPeriodicLift H e S, geoWeightedSection H Q e F t s n x ≤ C *
        ∫ y, geoWeightedSection H Q e F t s n y ∂metricCellMeasure H e S) :
    -(Fintype.card J:ℝ)/2 * Real.log C ≤
      (metricSectionGauge H Q e F t hQ hs hF hper hp hi).logDet -
        metricLogGram (metricSectionGram H Q e S F t n p) := by
  let N := metricSectionGauge H Q e F t hQ hs hF hper hp hi
  let G := metricSectionGram H Q e S F t n p
  obtain ⟨Z,hZ,ho⟩ := metricSectionGram_orthonormalize H Q hQ e hs F hF hper t hp hi
  have h₀ : Z.det ≠ 0 := by
    intro hz
    have h' := metricOrthonormalize_det hZ
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h'
    exact zero_ne_one h'
  have hG := metricSectionGram_posDef H Q hQ e hs F hF hper t hp hi
  have he : Real.log ‖Z.det‖ = metricLogGram G := by
    have h := metricLogGram_change hG h₀
    rw [hZ,metricLogGram_one] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hN (i) : N.size (Z.col i) ≤ Real.sqrt C := by
    refine metricSectionSup_upper H Q e hs F t fun x hx => ?_
    have hu := hb _ (ho.homogeneous i) x hx
    rw [ho.integral i,mul_one,← metricScaledEval_sq H Q hQ e F t x (ho.homogeneous i)] at hu
    exact Real.le_sqrt_of_sq_le hu
  let c := ((Real.sqrt C:ℝ):ℂ)⁻¹
  have hc : ‖c‖ = (Real.sqrt C)⁻¹ := by
    unfold c
    rw [norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcol : N.unitColumns (c • Z) := by
    intro i
    change N.size (c • Z.col i) ≤ 1
    rw [N.scale,hc,inv_mul_le_iff₀ (Real.sqrt_pos.mpr hC),mul_one]
    exact hN i
  have hd := N.det_le hcol
  rw [Matrix.det_smul,norm_mul,norm_pow,hc] at hd
  have hl := Real.log_le_log (mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hC)) _)
    (norm_pos_iff.mpr h₀)) hd
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr h₀),Real.log_pow,
    Real.log_inv,Real.log_sqrt hC.le,he] at hl
  change -(Fintype.card J:ℝ)/2 * Real.log C ≤ Real.log N.unitDet - metricLogGram G
  linarith

end
end Bogomolov
