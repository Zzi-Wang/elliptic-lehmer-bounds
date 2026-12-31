import Bogomolov.MetricCycleChart
import Bogomolov.GeoTanMass

/-! Integrating the uniform comparison of the Fubini–Study density and
the complex area Jacobian over a regular partition of a cycle. -/

open Set MeasureTheory Module MvPolynomial
open scoped ComplexInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I J A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m d g : ℕ} {H : PolarizedModel P}
    {e : polarizationSpace H ≃ₗ[ℂ] GeoParam g} {S T : Set A}
    (K : GeoDissection H (e.restrictScalars ℝ) S
      (geoCell H (e.restrictScalars ℝ) ∩ geoPeriodicLift H (e.restrictScalars ℝ) T))

variable (hs : IntegralProper P S) (hr : T ⊆ geoRegular P S)
    (ht : @IsClosed _ (zariski P) (S \ T)) (hne : T.Nonempty)

include hs hr ht hne in
theorem metricPiece_mass {c : ℝ} (hc : 0 ≤ c) :
    ∑' n, ∫⁻ z in metricPiece K n,
      ENNReal.ofReal (c * ((dimension P S).factorial : ℝ) *
        (geoComplexGram (K.chart n).param (metricParamLift (dimension P S) z)).det.re) =
      ENNReal.ofReal (c * geoMass H (e.restrictScalars ℝ) S) := by
  let π := metricEuclideanProjection (Fin (dimension P S))
  have hπ : MeasurableEmbedding π := π.toHomeomorph.measurableEmbedding
  have hp : MeasurePreserving (metricEuclideanProjection (Fin (dimension P S))) volume volume :=
    metric_gaussian_preserving _ fun x => (EuclideanSpace.norm_sq_eq x).symm
  have hc' := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (dimension P S).factorial)
  rw [geoMass,← mul_assoc,ENNReal.ofReal_mul hc',← K.complex_volume hs hr ht hne,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [metricPiece_image,← hp.setLIntegral_comp_emb hπ]
  simp_rw [metricParamLift_inverse,ENNReal.ofReal_mul hc']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

variable (p : J → MvPolynomial I ℂ) {N : ℕ} (o : Fin (N+1) ≃ J)
    (hu : ∀ x ∈ T, eval (P x) (p (o 0)) ≠ 0) {ε : ℝ}

include hu in
theorem metricPiece_bound (h : metricChartIneq H p e (dimension P S) d ε)
    (n : ℕ) (z) (hz : z ∈ metricPiece K n) :
    let γ := (K.chart n).param
    let φ := metricCycleChart K p o n
    let M := geoComplexGram γ (metricParamLift (dimension P S) z)
    let v := fsDensity (φ z) (frameColumns φ z)
    (1 - ε) * (d:ℝ)^dimension P S * ((dimension P S).factorial:ℝ) * M.det.re ≤ v ∧
    v ≤ (1 + ε) * (d:ℝ)^dimension P S * ((dimension P S).factorial:ℝ) * M.det.re := by
  let r := (_root_.finSuccEquiv N).symm.trans o
  have hr₀ : r none = o 0 := by simp [r]
  exact h r (K.chart n).param z (by rw [hr₀]; exact hu _ (metricCyclePoint_mem K n hz))
    ((K.chart n).holomorphic (K.withinChart n hz))
    ((K.chart n).complex_injective (K.withinChart n hz))

include hs hr ht hne hu in
theorem metricCycleChart_area (hε : 0 < ε) (hε' : ε < 1)
    (h : metricChartIneq H p e (dimension P S) d ε) :
    let A₀ := (fsArea (metricCycleChart K p o) (metricPiece K)).toReal
    let V := geoMass H (e.restrictScalars ℝ) S
    (1 - ε) * (d:ℝ)^dimension P S * V ≤ A₀ ∧ A₀ ≤ (1 + ε) * (d:ℝ)^dimension P S * V := by
  let V := geoMass H (e.restrictScalars ℝ) S
  let a := (1 - ε) * (d:ℝ)^dimension P S
  let b := (1 + ε) * (d:ℝ)^dimension P S
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hε'.le) (by positivity)
  have hb : 0 ≤ b := by unfold b; positivity
  have hV : 0 ≤ V := (geoMass_pos H (e.restrictScalars ℝ) hs).le
  let u := fsArea (metricCycleChart K p o) (metricPiece K)
  have h₁ : ENNReal.ofReal (a * V) ≤ u := by
    unfold V u fsArea
    rw [← metricPiece_mass K hs hr ht hne ha]
    refine tsum_le_tsum fun i => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (metricPiece_measurable K i)] with z hz
    exact ENNReal.ofReal_mono (metricPiece_bound K p o hu h i z hz).1
  have h₂ : u ≤ ENNReal.ofReal (b * V) := by
    unfold V u fsArea
    rw [← metricPiece_mass K hs hr ht hne hb]
    refine tsum_le_tsum fun i => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (metricPiece_measurable K i)] with z hz
    exact ENNReal.ofReal_mono (metricPiece_bound K p o hu h i z hz).2
  have h₁' := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂) h₁
  have h₂' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
  rw [ENNReal.toReal_ofReal (mul_nonneg ha hV)] at h₁'
  rw [ENNReal.toReal_ofReal (mul_nonneg hb hV)] at h₂'
  exact ⟨h₁',h₂'⟩

end
end Bogomolov
