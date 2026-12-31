import Bogomolov.GeoTanProjection
import Bogomolov.GeoTanDense
import Bogomolov.GeoTanDivergence

/-! Measurability and integrability of tangential divergence for the
geometric measure. The definition via orthogonal projection is
independent of any choice of local frames. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem geoProjTrace_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (W : Submodule ℝ E) (L : E →L[ℝ] E) :
    geoProjTrace W L = ∑ i, ⟪W.starProjection (b i),L (b i)⟫ := by
  unfold geoProjTrace geoTrace
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun _ _ => (W.inner_starProjection_left_eq_right _ _).symm

theorem geoProjTrace_bound (W : Submodule ℝ E) (L : E →L[ℝ] E) :
    ‖geoProjTrace W L‖ ≤ (finrank ℝ E : ℝ) * ‖L‖ := by
  let b := stdOrthonormalBasis ℝ E
  rw [geoProjTrace_sum b]
  apply (norm_sum_le _ _).trans
  have h (i) : ‖⟪W.starProjection (b i),L (b i)⟫‖ ≤ ‖L‖ := by
    apply (norm_inner_le_norm _ _).trans
    refine (mul_le_mul (W.norm_starProjection_apply_le _) (L.le_opNorm _)
      (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [b.norm_eq_one,one_mul,mul_one]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem geoProjTrace_zero (W : Submodule ℝ E) :
    geoProjTrace W 0 = 0 := by simp [geoProjTrace,geoTrace]

theorem geoProjTrace_sub (W : Submodule ℝ E) (L M : E →L[ℝ] E) :
    geoProjTrace W (L - M) = geoProjTrace W L - geoProjTrace W M := by
  unfold geoProjTrace geoTrace
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.toLinearMap_sub,map_sub]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoLiftPlane (S : Set A) (y : E) :=
  geoPlane D.toKummerPresentation e S (geoUniform D e y)

def geoTangentialDiv (S : Set A) (V : E → E) (y : E) :=
  geoProjTrace (geoLiftPlane D e S y) (fderiv ℝ V y)

theorem geoTangentialDiv_bound (S : Set A) (V : E → E) (y : E) :
    ‖geoTangentialDiv D e S V y‖ ≤ (finrank ℝ E : ℝ) * ‖fderiv ℝ V y‖ :=
  geoProjTrace_bound _ _

theorem geoTangentialDiv_zero (S : Set A) {V : E → E} {y : E} (hy : y ∉ tsupport V) :
    geoTangentialDiv D e S V y = 0 := by
  rw [geoTangentialDiv,fderiv_of_notMem_tsupport ℝ hy,geoProjTrace_zero]

theorem geoTangentialDiv_sub (S : Set A) {V W : E → E}
    (hv : ContDiff ℝ 1 V) (hw : ContDiff ℝ 1 W) :
    geoTangentialDiv D e S (V-W) = geoTangentialDiv D e S V - geoTangentialDiv D e S W := by
  funext y
  rw [geoTangentialDiv,fderiv_sub (hv.differentiable one_ne_zero y)
    (hw.differentiable one_ne_zero y),geoProjTrace_sub]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem geoLiftPlane_measurable (hs : IntegralProper P S) (v : E) :
    AEMeasurable (fun y => (geoLiftPlane D e S y).starProjection v)
      (geoCycleMeasure D e S) := by
  let _ := geoTopology D.toKummerPresentation
  let Z := geoPeriodicLift D e S
  let p := fun y : Z => geoUniform D e y.val
  have hp : Continuous p := (geoUniform_continuous D e).comp continuous_subtypeVal
  have h := geoPlane_graph D.toKummerPresentation e hp (S := S) fun y => y.prop
  exact (aemeasurable_restrict_iff_comap_subtype (geoPeriodicLift_closed D e hs.closed).measurableSet).mpr
    (geo_projection_measurable h v).aemeasurable

theorem geoTangentialDiv_aemeasurable (hs : IntegralProper P S) {V : E → E}
    (hv : ContDiff ℝ 1 V) :
    AEStronglyMeasurable (geoTangentialDiv D e S V) (geoCycleMeasure D e S) := by
  let b := stdOrthonormalBasis ℝ E
  apply AEMeasurable.aestronglyMeasurable
  unfold geoTangentialDiv
  simp_rw [geoProjTrace_sum b]
  apply Finset.aemeasurable_fun_sum
  intro i _
  exact ((geoLiftPlane_measurable D e hs (b i)).aestronglyMeasurable.inner
    (𝕜 := ℝ) ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).measurable.aestronglyMeasurable).aemeasurable

theorem geoTangentialDiv_integrable (hs : IntegralProper P S) {V : E → E}
    (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    Integrable (geoTangentialDiv D e S V) (geoCycleMeasure D e S) := by
  have _ := geoCycle_finite_compacts D e hs
  have hi := (hv.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := geoCycleMeasure D e S) (hc.fderiv ℝ)
  exact (hi.norm.const_mul (finrank ℝ E : ℝ)).mono'
    (geoTangentialDiv_aemeasurable D e hs hv) (ae_of_all _ (geoTangentialDiv_bound D e S V))

end
end Bogomolov