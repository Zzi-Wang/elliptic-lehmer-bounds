import Bogomolov.MetricOrbitValues
import Bogomolov.GeoTanRankApprox

/-! The ordinary and mixed cut moments are bounded linear tests in
the test tensor. All bounds are independent of the two cycles after
normalization by the mass of the initial cycle. -/

open Set Module LinearMap MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Module.End ℝ E)

def metricMixedCost (L : Module.End ℝ E) :=
  (finrank ℝ E:ℝ) * (geoLeviBound L + ‖LinearMap.toContinuousLinearMap L‖)

def metricCutCost (L : Module.End ℝ E) :=
  (finrank ℝ E:ℝ) * geoLeviBound L + metricMixedCost L

theorem metricMixedCost_nonneg : 0 ≤ metricMixedCost L := by
  have := geoLeviBound_nonneg L
  unfold metricMixedCost
  positivity

theorem metricCutCost_nonneg : 0 ≤ metricCutCost L := by
  have := geoLeviBound_nonneg L
  have := metricMixedCost_nonneg L
  unfold metricCutCost
  positivity

theorem metricMixedWeight_bound (V : Submodule ℝ E) (G : E →L[ℝ] E) :
    ‖geoMixedWeight L V.starProjection G‖ ≤ metricMixedCost L * ‖G‖ := by
  let A := LinearMap.toContinuousLinearMap L
  let P := V.starProjection
  have h₁ : ‖geoProjTrace V A / 2‖ ≤ geoLeviBound L := by
    rw [norm_div,Real.norm_ofNat]
    exact div_le_div_of_nonneg_right (geoProjTrace_bound _ _) (by norm_num)
  have h₂ : ‖A.comp (P.comp G)‖ ≤ ‖A‖ * ‖G‖ := by
    refine (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (P.opNorm_comp_le G).trans (mul_le_of_le_one_left (norm_nonneg _) V.starProjection_norm_le)
  have h₃ := (geoProjTrace_bound V (A.comp (P.comp G))).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  change ‖geoProjTrace V A / 2 * geoProjTrace V G - geoProjTrace V (A.comp (P.comp G))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul h₁ (geoProjTrace_bound V G) (norm_nonneg _)
    (geoLeviBound_nonneg L)) h₃).trans_eq ?_
  unfold metricMixedCost A
  ring

theorem metricMixedWeight_continuous :
    Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => geoMixedWeight L p.1 p.2) := by
  let A := LinearMap.toContinuousLinearMap L
  let T := metricTraceForm (1 : Module.End ℝ E)
  have hT (X : E →L[ℝ] E) : T X = trace ℝ E X.toLinearMap := by
    rw [show T = _ from rfl,metricTraceForm_apply,mul_one]
  have h (P G : E →L[ℝ] E) :
      geoMixedWeight L P G = T (P.comp A) / 2 * T (P.comp G) -
        T (P.comp (A.comp (P.comp G))) := by
    rw [hT,hT,hT]
    rfl
  simp_rw [h]
  fun_prop

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S T : Set A}
    (hs : IntegralProper P S) (ht : IntegralProper P T)

include hs in
theorem metricPlane_cell_integrable :
    Integrable (fun x => (geoLiftPlane H e S x).starProjection) (metricCellMeasure H e S) := by
  have _ := metricCellMeasure_finite H e hs
  obtain ⟨U,hm,hu⟩ := geoLift_frame_exists H e hs
  have hp := ae_restrict_of_ae (s := geoCell H e) hu
  refine (pairProjection_integrable (μ := metricCellMeasure H e S) hm (hp.mono fun _ h => h.1)).congr ?_
  filter_upwards [hp] with x hx
  exact ContinuousLinearMap.ext fun v => (pairProjection_star hx.1 hx.2 v).symm

include hs in
theorem metricMixedWeight_integrable {G : E → E →L[ℝ] E} (hG : Continuous G) :
    Integrable (fun x => geoMixedWeight L (geoLiftPlane H e S x).starProjection (G x))
      (metricCellMeasure H e S) := by
  have h₁ := (metricPlane_cell_integrable H e hs).aestronglyMeasurable
  have h₂ := metricCellMeasure_integrable H e hs hG
  have h₃ := (metricMixedWeight_continuous L).comp_aestronglyMeasurable
    (h₁.prodMk h₂.aestronglyMeasurable)
  exact (h₂.norm.const_mul (metricMixedCost L)).mono' h₃
    (ae_of_all _ fun _ => metricMixedWeight_bound L _ _)


include hs ht in
theorem metricCut_small {q b : ℝ} (hq : 0 < q) (hM : (metricCellMeasure H e T).real univ =
    q * (∫ x, geoLeviTrace H e S L x ∂metricCellMeasure H e S))
    {G : E → E →L[ℝ] E} (hb : ∀ x, ‖G x‖ ≤ b) :
    GeoCutApprox H e S T L G q (metricCutCost L * b) := by
  have _ := metricCellMeasure_finite H e hs
  have _ := metricCellMeasure_finite H e ht
  have hb' : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have h₁ : |geoCutMoment H e T G| ≤ ((finrank ℝ E:ℝ)*b) * (metricCellMeasure H e T).real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
      (geoProjTrace_bound _ _).trans (mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg _)))
  have h₂ : |geoMixedMoment H e S L G| ≤ metricMixedCost L*b *
      (metricCellMeasure H e S).real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
      (metricMixedWeight_bound L _ _).trans (mul_le_mul_of_nonneg_left (hb x)
        (metricMixedCost_nonneg L)))
  have h₃ : (∫ x, geoLeviTrace H e S L x ∂metricCellMeasure H e S) ≤
      geoLeviBound L * (metricCellMeasure H e S).real univ :=
    (le_abs_self _).trans (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x => geoLeviTrace_bound H e S L x))
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hq]
  refine (add_le_add (div_le_div_of_nonneg_right h₁ hq.le) h₂).trans ?_
  rw [hM,mul_left_comm ((finrank ℝ E:ℝ)*b),mul_div_cancel_left₀ _ hq.ne']
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (finrank ℝ E:ℝ)*b))
    le_rfl).trans_eq (by unfold metricCutCost; ring)

end
end Bogomolov
