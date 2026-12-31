import Bogomolov.CutMass
import Bogomolov.ProductRegular

/-! Volumes and mass of an individual cut in the doubling graph. -/
open Set Module NumberField MeasureTheory
namespace Bogomolov
noncomputable section


variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem metricCell_real_volume (S : Set A) :
    (metricCellMeasure H e S).real univ = geoMass H e S / (dimension P S).factorial := by
  rw [metricCellMeasure,Measure.real_def,Measure.restrict_apply_univ,geoMass,Measure.real_def]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm

theorem orbitTrace_total (hs : IntegralProper P S) :
    (∫ x, geoLeviTrace H e S 1 x ∂metricCellMeasure H e S) =
      (metricCellMeasure H e S).real univ * dimension P S := by
  have h : geoLeviTrace H e S 1 =ᵐ[metricCellMeasure H e S] fun _ => (dimension P S:ℝ) := by
    apply ae_restrict_of_ae
    filter_upwards [geoCycle_regular_ae H e hs] with x hx
    exact geoLeviTrace_one H e S (geoRegularOpen_subset _ _ hx)
  rw [integral_congr_ae h,integral_const,smul_eq_mul]

end
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

include H in
omit [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem orbitCut_degree {S T : Set A} {k d : ℕ} (hd : dimension P S = dimension P T + 1)
    (hf : ProjectiveFlag (orbitPair P k) S T 1 d) :
    (projectiveDegree P T:ℝ) = d * graphScale k * projectiveDegree P S := by
  obtain ⟨hs,hs'⟩ := H.orbitPair_degree hf.start_integral.1 k
  obtain ⟨_,ht⟩ := H.orbitPair_degree hf.integral.1 k
  have he := (hf.degree (orbitPair_nonzero H.nonzero k) (hs.trans hd)).2
  rw [ht,hs',hd,pow_succ] at he
  have h₁ : projectiveDegree P T = d * ((1+4^k:ℕ):ℤ) * projectiveDegree P S := by
    apply mul_left_cancel₀ (show ((1+4^k:ℕ):ℤ)^dimension P T ≠ 0 by positivity)
    exact he.trans (by ring)
  rw [h₁,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem orbitCutMass_of_volume (hv : ∀ (a : ArithAbove K) {S : Set A}, IntegralProper P S →
    (metricCellMeasure (archFiberModel H a.place) (D.archAxes H a.place)
      (h.placeLocus a.place a.over S)).real univ =
        (projectiveDegree P S : ℝ) / (dimension P S).factorial) :
    OrbitCutMass D H h := by
  refine ⟨hv,?_⟩
  intro a S T k d hs ht hd hf
  have hx := h.placeLocus_proper a.place a.over hs
  have hy := h.placeLocus_dimension a.place a.over S
  rw [orbitTrace_total _ _ hx,hv a ht,hv a hs,hy,hd,Nat.factorial_succ,orbitCut_degree H hd hf,
    Nat.cast_mul]
  have hne : (↑(dimension P T+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

end
end Bogomolov
