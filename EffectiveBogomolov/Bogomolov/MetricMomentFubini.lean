import Bogomolov.MetricMomentIntegral
import Bogomolov.ProductMixed

/-! Fubini for the three types of factored terms in a mixed
intersection on the product. -/

open Set Module LinearMap MeasureTheory
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def metricTraceForm (B : Module.End ℝ E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun X := trace ℝ E (X.toLinearMap * B)
    map_add' := by intros; simp only [ContinuousLinearMap.toLinearMap_add,add_mul,map_add]
    map_smul' := by
      intros
      simp only [ContinuousLinearMap.toLinearMap_smul,smul_mul_assoc,map_smul,RingHom.id_apply] }

theorem metricTraceForm_apply (B : Module.End ℝ E) (X : E →L[ℝ] E) :
    metricTraceForm B X = trace ℝ E (X.toLinearMap * B) := rfl

def metricCrossForm (A C : Module.End ℝ E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
  let b := LinearMap.mk₂ ℝ (fun X Y : E →L[ℝ] E => trace ℝ E (X.toLinearMap*A*Y.toLinearMap*C))
    (by intros; simp only [ContinuousLinearMap.toLinearMap_add,add_mul,map_add])
    (by intros; simp only [ContinuousLinearMap.toLinearMap_smul,smul_mul_assoc,map_smul])
    (by intros; simp only [ContinuousLinearMap.toLinearMap_add,mul_add,add_mul,map_add])
    (by intros; simp only [ContinuousLinearMap.toLinearMap_smul,mul_smul_comm,smul_mul_assoc,map_smul])
  toContinuousLinearMap (toContinuousLinearMap.toLinearMap.comp b)

theorem metricCrossForm_apply (A C : Module.End ℝ E) (X Y : E →L[ℝ] E) :
    metricCrossForm A C X Y = trace ℝ E (X.toLinearMap*A*Y.toLinearMap*C) := rfl

def metricInnerForm (C : Module.End ℝ E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip (LinearMap.toContinuousLinearMap C)).comp
    (innerSL ℝ (E := E))

theorem metricInnerForm_apply (C : Module.End ℝ E) (x y : E) :
    metricInnerForm C x y = ⟪x,C y⟫ := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem metricBilinear_integrable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Ω → Z} (hf : Integrable f μ) (B : Z →L[ℝ] Z →L[ℝ] ℝ) :
    Integrable (fun z => B (f z.1) (f z.2)) (μ.prod μ) :=
  hf.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hf

def metricProductKernel (A B C D : Module.End ℝ E) (d t : ℝ)
    (Q R : Ω → E →L[ℝ] E) (u : Ω → E) (f g : Ω → ℝ) (z : Ω × Ω) :=
  t * (d *
    (metricTraceForm B (Q z.1) * f z.2 + f z.1 * metricTraceForm B (Q z.2)) -
    2 * metricCrossForm A C (Q z.1) (Q z.2)) +
  t^2/(2*Real.pi) *
    ((metricTraceForm B (R z.1) * g z.2 + g z.1 * metricTraceForm B (R z.2)) / 2 -
      2 * metricInnerForm D (u z.1) (u z.2))

theorem metricProductKernel_integral (U V : Module.End ℝ E) (σ : Bool) (W : SquareWeights)
    (t : ℝ) {Q R : Ω → E →L[ℝ] E} {u : Ω → E} {f g : Ω → ℝ}
    (hQ : Integrable Q μ) (hR : Integrable R μ) (hu : Integrable u μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hz : (∫ x, u x ∂μ) = 0) :
    let A := (W.a:ℝ) • (adjoint U * U)
    let B := arithPadded (adjoint V * V) W.b W.l
    let C := (W.b:ℝ) • (adjoint V * V)
    let D := arithSigned σ (adjoint V * V) W.b
    (∫ z, metricProductKernel A B C D ((W.p:ℝ)-W.q) t Q R u f g z ∂μ.prod μ) =
      metricProjectedForm (∫ x, Q x ∂μ) (∫ x, R x ∂μ) (∫ x, f x ∂μ) (∫ x, g x ∂μ) U V W t := by
  intro A B C D
  let d := (W.p:ℝ)-W.q
  have h₁ := (metricTraceForm B).integrable_comp hQ
  have h₂ := (metricTraceForm B).integrable_comp hR
  have h₃ := metricBilinear_integrable hQ (metricCrossForm A C)
  have h₄ := metricBilinear_integrable hu (metricInnerForm D)
  have ha := (h₁.mul_prod hf).fun_add (hf.mul_prod h₁)
  have hb := (h₂.mul_prod hg).fun_add (hg.mul_prod h₂)
  have hL := (ha.const_mul d).sub' (h₃.const_mul 2)
  have hR' := (hb.div_const 2).sub' (h₄.const_mul 2)
  rw [show ((W.p:ℝ)-W.q) = d from rfl]
  unfold metricProductKernel
  rw [integral_add (hL.const_mul t) (hR'.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (ha.const_mul d) (h₃.const_mul 2),integral_sub (hb.div_const 2) (h₄.const_mul 2),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_div,
    integral_add (h₁.mul_prod hf) (hf.mul_prod h₁),integral_add (h₂.mul_prod hg) (hg.mul_prod h₂),
    integral_prod_bilin _ hQ hQ,integral_prod_bilin _ hu hu,hz,map_zero]
  rw [integral_prod_mul (fun x => metricTraceForm B (Q x)) f,
    integral_prod_mul f (fun x => metricTraceForm B (Q x)),
    integral_prod_mul (fun x => metricTraceForm B (R x)) g,
    integral_prod_mul g (fun x => metricTraceForm B (R x))]
  simp_rw [(metricTraceForm B).integral_comp_comm hQ,
    (metricTraceForm B).integral_comp_comm hR,metricTraceForm_apply,metricCrossForm_apply]
  unfold metricProjectedForm
  dsimp only [A,B,C,d]
  ring

end
end Bogomolov
