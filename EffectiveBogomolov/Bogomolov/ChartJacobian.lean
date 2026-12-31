import Bogomolov.FSGram
import Bogomolov.Multiplicity
import Mathlib.RingTheory.Complex

/-! Differential of the hyperplane incidence equation in affine
coordinates. The source and target have the same complex dimension. -/
namespace Bogomolov
open MeasureTheory Matrix Set
open scoped ENNReal
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (φ : (J → ℂ) → I → ℂ) (b : J → I → ℂ)

def cutLinear : (I → ℂ) →L[ℂ] (J → ℂ) :=
  -(Matrix.of b).mulVecLin.toContinuousLinearMap

omit [Fintype J] [DecidableEq J] in
theorem cutLinear_apply (z : I → ℂ) (j : J) :
    cutLinear b z j = -(b j ⬝ᵥ z) := rfl

def cutValue (x : J → ℂ) := cutLinear b (φ x)

def frameColumns (x : J → ℂ) (j : J) : I → ℂ :=
  fderiv ℂ φ x (Pi.basisFun ℂ J j)

def cutJac (x : J → ℂ) := (cutLinear b).comp (fderiv ℂ φ x)

theorem cutJac_matrix (x : J → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ J) (Pi.basisFun ℂ J) (cutJac φ b x).toLinearMap =
      -cutMatrix (frameColumns φ x) b := by
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr]
  rfl

theorem cutJac_det (x : J → ℂ) :
    |((cutJac φ b x).restrictScalars ℝ).det| =
      ‖(cutMatrix (frameColumns φ x) b).det‖^2 := by
  change |((cutJac φ b x).toLinearMap.restrictScalars ℝ).det| = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,
    ← LinearMap.det_toMatrix (Pi.basisFun ℂ J),cutJac_matrix,Matrix.det_neg]
  simp

theorem cutJac_formula {x : J → ℂ} (h : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ (cutValue φ b) x).det| =
      ‖(cutMatrix (frameColumns φ x) b).det‖^2 := by
  have hd : HasFDerivAt (cutValue φ b) (cutJac φ b x) x :=
    (cutLinear b).hasFDerivAt.comp x h.hasFDerivAt
  rw [(hd.restrictScalars ℝ).fderiv,cutJac_det]

def chartNormal (z : I → ℂ) : ℝ := ∏ j, chartWeight z (b j)
def matrixNormal : ℝ := ∏ j, productWeight (b j)

omit [DecidableEq J] in
theorem combined_density (x : J → ℂ) :
    productWeight (cutValue φ b x) * matrixNormal b = chartNormal b (φ x) := by
  rw [chartNormal,matrixNormal,productWeight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [cutValue,cutLinear_apply,chartWeight,gaussWeight,norm_neg]
  exact mul_comm _ _


def affineWeight (a : J → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (productWeight a * matrixNormal b)

def mixedJacobian (x : J → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (chartNormal b (φ x)) *
    ENNReal.ofReal (‖(cutMatrix (frameColumns φ x) b).det‖^2)

theorem cut_multiplicity (s : Set (J → ℂ)) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℂ 1 φ x) :
    (∫⁻ a, multiplicityAt (cutValue φ b) s a * affineWeight b a) =
      ∫⁻ x in s, mixedJacobian φ b x := by
  have hc (x) (hx : x ∈ s) : ContDiffAt ℝ 1 (cutValue φ b) x :=
    ((cutLinear b).contDiff.contDiffAt.comp x (hf x hx)).restrict_scalars ℝ
  have hm : Measurable (affineWeight b) :=
    (productWeight_continuous.measurable.mul measurable_const).ennreal_ofReal
  rw [multiplicity_change_of_variables volume hs hc _ hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [affineWeight,mixedJacobian,combined_density,cutJac_formula φ b
    ((hf x hx).differentiableAt one_ne_zero)]
  exact mul_comm _ _

theorem mixedJacobian_average (x : J → ℂ) :
    (∫⁻ b, mixedJacobian φ b x) =
      ENNReal.ofReal (fsDensity (φ x) (frameColumns φ x)) :=
  chart_gram_integral _ _


theorem jacKernel_continuous :
    Continuous (fun p : (J → I → ℂ) × (I → ℂ) × (J → I → ℂ) =>
      chartNormal p.1 p.2.1 * ‖(cutMatrix p.2.2 p.1).det‖^2) := by
  have h : Continuous (fun p : (J → I → ℂ) × (I → ℂ) × (J → I → ℂ) =>
      (cutMatrix p.2.2 p.1).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [cutMatrix,Matrix.of_apply,dotProduct]
    fun_prop
  have ha : Continuous (fun p : (J → I → ℂ) × (I → ℂ) × (J → I → ℂ) =>
      chartNormal p.1 p.2.1) := by
    unfold chartNormal chartWeight productWeight gaussWeight dotProduct
    fun_prop
  exact ha.mul (h.norm.pow 2)

theorem mixedJacobian_ae (s : Set (J → ℂ)) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℂ 1 φ x) :
    AEMeasurable (Function.uncurry (mixedJacobian φ)) (volume.prod (volume.restrict s)) := by
  have hφ : ContinuousOn φ s :=
    continuousOn_of_forall_continuousAt fun x hx => (hf x hx).continuousAt
  have hd : ContinuousOn (frameColumns φ) s := by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    apply continuousAt_pi.mpr
    intro j
    exact ((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  let u := fun p : (J → I → ℂ) × (J → ℂ) => (p.1,φ p.2,frameColumns φ p.2)
  have h : AEMeasurable u (volume.prod (volume.restrict s)) :=
    measurable_fst.aemeasurable.prodMk
      (((hφ.aemeasurable hs).prodMk (hd.aemeasurable hs)).comp_snd)
  have hw (c : J → I → ℂ) (x : J → ℂ) :
      0 ≤ chartNormal c (φ x) := Finset.prod_nonneg fun _ _ => (chartWeight_pos _ _).le
  have he : Function.uncurry (mixedJacobian φ) = (fun p : (J → I → ℂ) × (J → ℂ) =>
      ENNReal.ofReal (chartNormal (u p).1 (u p).2.1 *
        ‖(cutMatrix (u p).2.2 (u p).1).det‖^2)) := by
    funext p
    exact (ENNReal.ofReal_mul (hw _ _)).symm
  rw [he]
  exact (jacKernel_continuous.measurable.comp_aemeasurable h).ennreal_ofReal

theorem affine_crofton (s : Set (J → ℂ)) (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, ContDiffAt ℂ 1 φ x) :
    (∫⁻ b : J → I → ℂ, ∫⁻ a, multiplicityAt (cutValue φ b) s a * affineWeight b a) =
      ∫⁻ x in s, ENNReal.ofReal (fsDensity (φ x) (frameColumns φ x)) := by
  simp_rw [fun c => cut_multiplicity φ c s hs hf]
  rw [lintegral_lintegral_swap (mixedJacobian_ae φ s hs hf)]
  simp_rw [mixedJacobian_average]

end
end Bogomolov
