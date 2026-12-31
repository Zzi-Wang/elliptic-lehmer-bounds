import Bogomolov.MetricInvariant

/-! Levi forms in different projective trivializations. The same real
bilinear form is obtained in every degree-one frame at every point on
the uniformizing vector space. -/

open Filter Topology MvPolynomial InnerProductSpace
open scoped Laplacian ContDiff
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {f g : E → ℝ} {x : E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem metric_affine_analytic (x u : E) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => x + t • u) z :=
  analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)

theorem metric_line_laplacian (u : E) (z : ℂ) (hf : ContDiffAt ℝ 2 f (x + z • u)) :
    Δ (fun t : ℂ => f (x + t • u)) z =
      2 * Real.pi * leviPair f (x + z • u) u u := by
  have h (k : ℂ → ℝ) : Δ k z = Δ (fun t => k (z+t)) 0 := by
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_comp_add_left,add_zero]
  rw [h]
  simp only [add_smul,← add_assoc]
  exact leviPair_laplacian hf _

theorem leviPair_log_correction {h : E → ℂ} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : AnalyticAt ℂ h x)
    (hn : h x ≠ 0) (he : ∀ᶠ z in 𝓝 x, f z = a*g z - Real.log ‖h z‖) (u v : E) :
    leviPair f x u v = a * leviPair g x u v := by
  have hd (w : E) : leviPair f x w w = a * leviPair g x w w := by
    let p (t : ℂ) := x + t • w
    have hp : AnalyticAt ℂ p 0 := metric_affine_analytic x w 0
    have hp₀ : p 0 = x := by simp [p]
    have ht : Tendsto p (𝓝 0) (𝓝 x) := hp₀ ▸ hp.continuousAt.tendsto
    let z (t : ℂ) := Real.log ‖h (p t)‖
    have hz : HarmonicAt z 0 := (hh.comp_of_eq hp hp₀).harmonicAt_log_norm
      (by simpa [Function.comp_apply,hp₀])
    have hg' : ContDiffAt ℝ 2 (g ∘ p) 0 := metric_line_smooth hg w
    have h₁ : ContDiffAt ℝ 2 (a • (g ∘ p)) 0 := contDiffAt_const.smul hg'
    have h₂ : (f ∘ p) =ᶠ[𝓝 0] a • (g ∘ p) - z := ht.eventually he
    have hl : Δ (f ∘ p) 0 = a * Δ (g ∘ p) 0 := by
      rw [(laplacian_congr_nhds h₂).self_of_nhds,h₁.laplacian_sub hz.1,
        laplacian_smul _ hg',hz.2.self_of_nhds,Pi.zero_apply,sub_zero,smul_eq_mul]
    change Δ (fun t : ℂ => f (x+t • w)) 0 = a * Δ (fun t : ℂ => g (x+t • w)) 0 at hl
    rw [leviPair_laplacian hf,leviPair_laplacian hg,mul_left_comm a] at hl
    exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) hl
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [leviPair_polarize hf,mul_left_comm (2:ℝ) a,leviPair_polarize hg,hd,hd,hd]
  ring

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m d : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

def metricOriginFrame := (geoExp_holomorphic H 0).choose

theorem metricOriginFrame_spec : metricFrame P (geoExp H) (metricOriginFrame H) 0 :=
  (geoExp_holomorphic H 0).choose_spec

def canonicalLevi (u v : geoLie H.toKummerPresentation) :=
  leviPair (Q.green complexValue ∘ metricOriginFrame H) 0 u v

def metricLocalSection (s : MvPolynomial I ℂ) (d : ℕ)
    (z : geoLie H.toKummerPresentation) :=
  Q.sectionNorm complexValue d s (geoClass H.toKummerPresentation (geoExp H z))

def metricPotential (s : MvPolynomial I ℂ) (d : ℕ)
    (z : geoLie H.toKummerPresentation) := -Real.log (metricLocalSection H Q s d z)

variable (hQ : Q.represents P)
include hQ

theorem canonicalLevi_frame {p : geoLie H.toKummerPresentation → I → ℂ}
    {a : geoLie H.toKummerPresentation} (hp : metricFrame P (geoExp H) p a)
    (u v : geoLie H.toKummerPresentation) :
    leviPair (Q.green complexValue ∘ p) a u v = canonicalLevi H Q u v :=
  hp.levi_invariant H Q hQ (metricOriginFrame_spec H) u v

theorem metricPotential_smooth {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    {a : geoLie H.toKummerPresentation} (hn : eval (P (geoExp H a)) s ≠ 0) :
    ContDiffAt ℝ ∞ (metricPotential H Q s d) a :=
  H.section_smooth Q hQ (geoExp_holomorphic H a) (geoExp_holomorphic H 0) hs hn

theorem metricPotential_levi {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    {a : geoLie H.toKummerPresentation} (hn : eval (P (geoExp H a)) s ≠ 0)
    (u v : geoLie H.toKummerPresentation) :
    leviPair (metricPotential H Q s d) a u v = d * canonicalLevi H Q u v := by
  obtain ⟨p,hp⟩ := geoExp_holomorphic H a
  change metricFrame P (geoExp H) p a at hp
  have he := metric_analytic_poly (p := p) (fun i => geo_analytic_coord hp.1 i) s
  have hn' : eval (p a) s ≠ 0 := by
    obtain ⟨c,hc,he'⟩ := hp.2.self_of_nhds
    rw [he',hs.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hn
  rw [← canonicalLevi_frame H Q hQ hp]
  apply leviPair_log_correction ((metricPotential_smooth H Q hQ hs hn).of_le (by simp))
    ((hp.green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)) he hn'
  filter_upwards [hp.near,he.continuousAt.eventually_ne hn'] with z hz hnz
  have hv := hz.valid Q hQ
  rw [metricPotential,metricLocalSection,hz.class_eq H.toKummerPresentation hv.1,
    Q.sectionLog_mk complexValue hs hv hnz]
  rfl

theorem metricPotential_laplacian {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (a u : geoLie H.toKummerPresentation) {z : ℂ}
    (hn : eval (P (geoExp H (a + z • u))) s ≠ 0) :
    Δ (fun t : ℂ => metricPotential H Q s d (a+t • u)) z =
      2 * Real.pi * (d * canonicalLevi H Q u u) := by
  rw [metric_line_laplacian _ _ ((metricPotential_smooth H Q hQ hs hn).of_le (by simp)),
    metricPotential_levi H Q hQ hs hn]


theorem metricLocalSection_eq {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (a : geoLie H.toKummerPresentation) :
    metricLocalSection H Q s d a =
      ‖eval (P (geoExp H a)) s‖ * Q.weight complexValue (P (geoExp H a)) ^ d :=
  Q.sectionNorm_mk complexValue hs (Q.valid_of_represents hQ _)

theorem metricLocalSection_nonzero {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (a : geoLie H.toKummerPresentation) :
    0 < metricLocalSection H Q s d a ↔ eval (P (geoExp H a)) s ≠ 0 := by
  rw [metricLocalSection_eq H Q hQ hs,mul_pos_iff_of_pos_right (pow_pos (Q.weight_pos _ _) _),
    norm_pos_iff]

omit hQ in
theorem metric_nonzero_near {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    {a : geoLie H.toKummerPresentation} (hn : eval (P (geoExp H a)) s ≠ 0) :
    ∀ᶠ z in 𝓝 a, eval (P (geoExp H z)) s ≠ 0 := by
  let _ := geoTopology H.toKummerPresentation
  exact ((geoExp_continuous H).continuousAt (x := a)).tendsto.eventually
    ((geo_basic_open H.toKummerPresentation hs).eventually_mem hn)

end
end Bogomolov
