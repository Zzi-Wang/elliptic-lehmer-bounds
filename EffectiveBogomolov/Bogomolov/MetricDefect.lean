import Bogomolov.MetricAddition
import Bogomolov.MetricSectionSubmean

/-! In analytic frames the parallelogram defect is a logarithm of the
modulus of a holomorphic unit, up to a constant. This expression is
local and does not require globally continuous homogeneous vectors. -/

open MvPolynomial Filter Topology
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

omit [Fintype I] in
theorem metric_analytic_poly {p : E → I → ℂ} {x : E} (hp : ∀ i,
    AnalyticAt ℂ (fun z => p z i) x) (f : MvPolynomial I ℂ) :
    AnalyticAt ℂ (fun z => eval (p z) f) x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add f g h k => simp only [map_add]; exact h.fun_add k
  | mul_X f i h => simp only [map_mul,eval_X]; exact h.fun_mul (hp i)

def localDefect (f g : E → ℝ) (z : E × E) :=
  f (z.1 + z.2) + f (z.1 - z.2) - 2 * (f z.1 + g z.2)

theorem PolarizedModel.defect_unit (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) (e : E →+ A) {x : E} {p q : E → I → ℂ}
    (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q 0)
    (h₁ : ∀ᶠ z in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ p z = a • P (e z))
    (h₂ : ∀ᶠ z in 𝓝 0, ∃ a : ℂ, a ≠ 0 ∧ q z = a • P (e z)) :
    ∃ u : E × E → ℂ, AnalyticAt ℂ u (x,0) ∧ u (x,0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (x,0), localDefect (Q.green complexValue ∘ p) (Q.green complexValue ∘ q) z =
        -Real.log ‖u z‖ - 2 * Q.green complexValue (P 0) := by
  let a : E × E := (x,0)
  let X (z : E × E) := boxCoords (p z.1) (q z.2)
  let Y (z : E × E) := boxCoords (p (z.1 + z.2)) (p (z.1 - z.2))
  have hn : p x ≠ 0 := by
    obtain ⟨c,hc,he⟩ := h₁.self_of_nhds
    rw [he]
    exact smul_ne_zero hc (H.nonzero _)
  have hY : Y a ≠ 0 := by simpa [Y,a] using boxCoords_ne hn hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hY
  have hi' : Y a i ≠ 0 := hi
  have hx : AnalyticAt ℂ (fun z : E × E => z.1+z.2) a :=
    analyticAt_fst.fun_add analyticAt_snd
  have hy : AnalyticAt ℂ (fun z : E × E => z.1-z.2) a :=
    analyticAt_fst.fun_sub analyticAt_snd
  have hpa : AnalyticAt ℂ p (a.1+a.2) := by simpa [a]
  have hpb : AnalyticAt ℂ p (a.1-a.2) := by simpa [a]
  have hv : AnalyticAt ℂ (fun z => Y z i) a :=
    (geo_analytic_coord (hpa.comp_of_eq hx rfl) i.1).fun_mul (geo_analytic_coord (hpb.comp_of_eq hy rfl) i.2)
  have hw : AnalyticAt ℂ (fun z => H.rigidAddition.act (X z) i) a :=
    metric_analytic_poly (p := X) (fun k =>
      (geo_analytic_coord (hp.comp_of_eq (analyticAt_fst (p := a)) rfl) k.1).fun_mul
        (geo_analytic_coord (hq.comp_of_eq (analyticAt_snd (p := a)) rfl) k.2)) _
  let u (z : E × E) := H.rigidAddition.act (X z) i / Y z i
  have hu : ∀ᶠ z in 𝓝 a, u z ≠ 0 ∧
      localDefect (Q.green complexValue ∘ p) (Q.green complexValue ∘ q) z =
        -Real.log ‖u z‖ - 2 * Q.green complexValue (P 0) := by
    have h₃ : ∀ᶠ z in 𝓝 a, ∃ c : ℂ, c ≠ 0 ∧ p (z.1+z.2) = c • P (e z.1 + e z.2) := by
      simp_rw [← map_add]
      exact hx.continuousAt.tendsto.eventually (show ∀ᶠ z in 𝓝 (a.1+a.2), _ by simpa [a])
    have h₄ : ∀ᶠ z in 𝓝 a, ∃ c : ℂ, c ≠ 0 ∧ p (z.1-z.2) = c • P (e z.1 - e z.2) := by
      simp_rw [← map_sub]
      exact hy.continuousAt.tendsto.eventually (show ∀ᶠ z in 𝓝 (a.1-a.2), _ by simpa [a])
    filter_upwards [(continuous_fst.continuousAt (x := a)).tendsto.eventually h₁,
      (continuous_snd.continuousAt (x := a)).tendsto.eventually h₂,h₃,h₄,
      hv.continuousAt.eventually_ne hi'] with z h1 h2 h3 h4 hz
    obtain ⟨b,hb,eb⟩ := h1
    obtain ⟨c,hc,ec⟩ := h2
    obtain ⟨d,hd,ed⟩ := h3
    obtain ⟨l,hl,el⟩ := h4
    obtain ⟨t,ht,he,ht'⟩ := H.green_frames Q hQ _ _ hb hc hd hl eb ec ed el
    have et : u z = t := (div_eq_iff hz).mpr (congrFun he i)
    have hh := ht' complexValue
    rw [et]
    refine ⟨ht,?_⟩
    change Real.log ‖t‖ + _ = _ at hh
    simp only [localDefect,Function.comp_apply]
    linarith
  exact ⟨u,hw.fun_div hv hi',hu.self_of_nhds.1,hu.mono fun _ h => h.2⟩

end
end Bogomolov
