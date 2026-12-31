import Bogomolov.MetricCompressionBound
import Bogomolov.MetricPatch
import Bogomolov.GeoTanComplexVolume

/-! Pullback of the curvatures of the symmetric translated embeddings
to arbitrary holomorphic parametrizations in the universal cover. -/

open Matrix MeasureTheory Module MvPolynomial
open scoped ComplexInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

def metricParamLift (a : ℕ) : (Fin a → ℂ) ≃L[ℂ] GeoParam a :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin a => ℂ)).symm

theorem metricParamLift_basis (a : ℕ) (i : Fin a) :
    metricParamLift a (Pi.basisFun ℂ (Fin a) i) = (EuclideanSpace.basisFun (Fin a) ℂ) i := by
  rw [Pi.basisFun_apply,EuclideanSpace.basisFun_apply]
  exact PiLp.toLp_single (β := fun _ : Fin a => ℂ) 2 i (1:ℂ)

theorem metricParamLift_inverse (a : ℕ) (z : GeoParam a) :
    metricParamLift a (metricEuclideanProjection (Fin a) z) = z := rfl

variable {I J A κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [AddCommGroup A]
    {P : A → I → ℂ} {m d a g : ℕ} (H : PolarizedModel P)
    (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ)
    (e : polarizationSpace H ≃ₗ[ℂ] GeoParam g) (r : Option κ ≃ J)
    (γ : GeoParam a → GeoParam g)
    (hp : ∀ j, (p j).IsHomogeneous d) (hQ : Q.represents P)
    {z : Fin a → ℂ}
    (hz : eval (P (geoUniform H (e.restrictScalars ℝ) (γ (metricParamLift a z))))
      (p (r none)) ≠ 0)
    (hγ : AnalyticAt ℂ γ (metricParamLift a z))

def metricParamChart (z : Fin a → ℂ) :=
  fsSystemChart H p r (e.symm (γ (metricParamLift a z)))

include hp hz hγ in
theorem metricParamChart_analytic : AnalyticAt ℂ (metricParamChart H p e r γ) z := by
  have h := fsSystemChart_analytic H p r hp (x := e.symm (γ (metricParamLift a z))) hz
  exact h.comp_of_eq ((e.symm.toContinuousLinearEquiv.analyticAt _).comp
    (hγ.comp ((metricParamLift a).analyticAt z))) rfl

include hp hz hγ in
theorem metricParamChart_column (i : Fin a) :
    frameColumns (metricParamChart H p e r γ) z i =
      fderiv ℂ (fsSystemChart H p r) (e.symm (γ (metricParamLift a z)))
        (e.symm (fderiv ℂ γ (metricParamLift a z) (EuclideanSpace.basisFun (Fin a) ℂ i))) := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let U := (metricParamLift a).toContinuousLinearMap
  have h : DifferentiableAt ℂ (fsSystemChart H p r) (L (γ (U z))) :=
    (fsSystemChart_analytic H p r hp hz).differentiableAt
  have h' : DifferentiableAt ℂ (γ ∘ U) z := hγ.differentiableAt.comp z U.differentiableAt
  change fderiv ℂ (fsSystemChart H p r ∘ L ∘ γ ∘ U) z _ = _
  rw [fderiv_comp z h (L.differentiableAt.comp z h'),
    fderiv_comp z L.differentiableAt h',L.fderiv,fderiv_comp z (show DifferentiableAt ℂ γ (U z) from hγ.differentiableAt)
      U.differentiableAt,U.fderiv,← metricParamLift_basis]
  rfl

include hp hQ hz hγ in
theorem metricParamChart_gram [Fintype J] (B : MetricSesq (GeoParam g))
    (hB : ∀ u v, B u v = systemCurvature H Q p d (e.symm (γ (metricParamLift a z)))
      (e.symm u) (e.symm v)) :
    fsGram (metricParamChart H p e r γ z) (frameColumns (metricParamChart H p e r γ) z) =
      metricCompression B (fderiv ℂ γ (metricParamLift a z)).toLinearMap
        (EuclideanSpace.basisFun (Fin a) ℂ) := by
  ext i j
  rw [fsGram,Matrix.of_apply,metricParamChart_column H p e r γ hp hz hγ i,
    metricParamChart_column H p e r γ hp hz hγ j,metricCompression,Matrix.of_apply,hB]
  exact (systemCurvature_chart H Q p r hp hQ (x := e.symm (γ (metricParamLift a z))) hz _ _).symm

def metricChartIneq (a d : ℕ) (ε : ℝ) :=
  ∀ {N : ℕ} (r : Option (Fin N) ≃ J) (γ : GeoParam a → GeoParam g) (z : Fin a → ℂ),
    eval (P (geoUniform H (e.restrictScalars ℝ) (γ (metricParamLift a z))))
      (p (r none)) ≠ 0 →
    AnalyticAt ℂ γ (metricParamLift a z) →
    Function.Injective (fderiv ℂ γ (metricParamLift a z)) →
    let φ := metricParamChart H p e r γ
    let M := geoComplexGram γ (metricParamLift a z)
    (1 - ε) * (d:ℝ)^a * (a.factorial:ℝ) * M.det.re ≤ fsDensity (φ z) (frameColumns φ z) ∧
    fsDensity (φ z) (frameColumns φ z) ≤ (1 + ε) * (d:ℝ)^a * (a.factorial:ℝ) * M.det.re

include hQ in
theorem metricChartIneq_exists (he : ∀ u v, inner ℂ (e u) (e v) = metricHermitian H Q u v)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → polarizationSpace H,
      metricChartIneq H (shiftSystem H s) e a (shiftDegree (Fin n)) ε := by
  let b := EuclideanSpace.basisFun (Fin g) ℂ
  let w := EuclideanSpace.basisFun (Fin a) ℂ
  obtain ⟨η,hη,hcmp⟩ := metricCompression_scaled b w hε
  obtain ⟨n,hn,s,hs⟩ := metric_levi_approximation H Q e b hQ hη
  let q := shiftDegree (Fin n)
  let p := shiftSystem H s
  have hq : 0 < (q:ℝ) := by unfold q shiftDegree; positivity
  refine ⟨n,hn,s,?_⟩
  intro N r γ z hz hγ hi
  let y := metricParamLift a z
  let x := e.symm (γ y)
  obtain ⟨B,hB⟩ := systemCurvature_sesq H Q p e (shiftSystem_degree H s)
    (shiftSystem_ne H s) hQ x
  have hb (i j) : ‖B (b i) (b j) - ((q:ℝ):ℂ) * inner ℂ (b i) (b j)‖ ≤ (q:ℝ)*η := by
    rw [hB,systemCurvature,← he,e.apply_symm_apply,e.apply_symm_apply,
      Complex.ofReal_natCast,add_sub_cancel_left]
    exact hs i j x
  have h := hcmp q hq B hb (fderiv ℂ γ y).toLinearMap hi
  dsimp only
  rw [fsDensity,Fintype.card_fin,metricParamChart_gram H Q p e r γ
    (shiftSystem_degree H s) hQ hz hγ B hB]
  simp only [w,Fintype.card_fin,ContinuousLinearMap.coe_coe,EuclideanSpace.basisFun_apply] at h
  constructor
  · rw [mul_comm _ (a.factorial:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)
  · rw [mul_comm _ (a.factorial:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)

end
end Bogomolov
