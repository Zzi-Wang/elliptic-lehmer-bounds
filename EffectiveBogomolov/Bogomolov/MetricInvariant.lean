import Bogomolov.MetricLevi

/-! Translation invariance of the Levi form. A logarithmic holomorphic
unit disappears after restriction to a complex line and application
of the Laplacian. The full bilinear identity follows by polarization. -/

open Filter Topology InnerProductSpace
open scoped ContDiff Laplacian
namespace Bogomolov
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {x : E} {f g : E → ℝ}

theorem metric_line_smooth (hf : ContDiffAt ℝ 2 f x) (u : E) :
    ContDiffAt ℝ 2 (fun z : ℂ => f (x + z • u)) 0 := by
  let a := fun z : ℂ => x + metricLine u z
  have ha : ContDiffAt ℝ 2 a 0 := contDiffAt_const.add (metricLine u).contDiff.contDiffAt
  have h : ContDiffAt ℝ 2 f (a 0) := by simpa [a]
  exact h.comp _ ha

theorem metric_defect_laplacian (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g 0)
    (u : E) :
    Δ (fun z : ℂ => localDefect f g (x,z • u)) 0 =
      4*Real.pi * (leviPair f x u u - leviPair g 0 u u) := by
  let p (v : E) := fun z : ℂ => f (x + z • v)
  let q := fun z : ℂ => g (0 + z • u)
  let c := fun _ : ℂ => f x
  have h₁ : ContDiffAt ℝ 2 (p u) 0 := metric_line_smooth hf u
  have h₂ : ContDiffAt ℝ 2 (p (-u)) 0 := metric_line_smooth hf _
  have h₃ : ContDiffAt ℝ 2 q 0 := metric_line_smooth hg u
  have h₄ : ContDiffAt ℝ 2 c 0 := contDiffAt_const
  have h₁₂ : ContDiffAt ℝ 2 (p u + p (-u)) 0 := h₁.add h₂
  have h₄₃ : ContDiffAt ℝ 2 (c + q) 0 := h₄.add h₃
  have h₅ : ContDiffAt ℝ 2 ((2:ℝ) • (c+q)) 0 := contDiffAt_const.smul (h₄.add h₃)
  have he : (fun z : ℂ => localDefect f g (x,z • u)) =
      (p u + p (-u)) - (2:ℝ) • (c+q) := by
    ext
    simp [p,q,c,localDefect,sub_eq_add_neg]
    ring
  rw [he,h₁₂.laplacian_sub h₅,h₁.laplacian_add h₂,
    laplacian_smul (2:ℝ) h₄₃,h₄.laplacian_add h₃]
  unfold p c q
  rw [leviPair_laplacian hf,leviPair_laplacian hf,leviPair_laplacian hg,
    leviPair_neg,laplacian_const,Pi.zero_apply,smul_eq_mul]
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem metric_defect_harmonic {u : E × E → ℂ} {C : ℝ}
    (hu : AnalyticAt ℂ u (x,0)) (hn : u (x,0) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (x,0), localDefect f g z = -Real.log ‖u z‖ - C)
    (v : E) : HarmonicAt (fun z : ℂ => localDefect f g (x,z • v)) 0 := by
  let p (z : ℂ) := (x,z • v)
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.prod (analyticAt_id.fun_smul analyticAt_const)
  have hp₀ : p 0 = (x,0) := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 (x,0)) := hp₀ ▸ hp.continuousAt.tendsto
  have h : HarmonicAt (fun z => Real.log ‖u (p z)‖) 0 :=
    (hu.comp_of_eq hp hp₀).harmonicAt_log_norm (by simpa [Function.comp_apply,hp₀])
  have hc : HarmonicAt (fun _ : ℂ => C) 0 := harmonicAt_const C
  exact (harmonicAt_congr_nhds (show (fun z : ℂ => localDefect f g (x,z • v)) =ᶠ[𝓝 0]
    -(fun z => Real.log ‖u (p z)‖) - (fun _ => C) from ht.eventually he)).mpr (h.neg.sub hc)

theorem metric_levi_equal (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g 0)
    (hd : ∀ v : E, HarmonicAt (fun z : ℂ => localDefect f g (x,z • v)) 0) (u v : E) :
    leviPair f x u v = leviPair g 0 u v := by
  have h (a : E) : leviPair f x a a = leviPair g 0 a a := by
    have hh := (hd a).2.self_of_nhds
    rw [metric_defect_laplacian hf hg,Pi.zero_apply] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [leviPair_polarize hf,leviPair_polarize hg,h,h,h]

variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    {e : E →+ A} {p q : E → I → ℂ} {m : ℕ}
    (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    [FiniteDimensional ℝ E]

include H hQ in
theorem metricFrame.levi_invariant (hp : metricFrame P e p x) (hq : metricFrame P e q 0)
    (u v : E) : leviPair (Q.green complexValue ∘ p) x u v =
      leviPair (Q.green complexValue ∘ q) 0 u v := by
  obtain ⟨U,hU,hn,he⟩ := H.defect_unit Q hQ e hp.1 hq.1 hp.2 hq.2
  exact metric_levi_equal ((hp.green_smooth H Q hQ hq).of_le (by simp))
    ((hq.green_smooth H Q hQ hq).of_le (by simp)) (metric_defect_harmonic hU hn he) u v

end
end Bogomolov
