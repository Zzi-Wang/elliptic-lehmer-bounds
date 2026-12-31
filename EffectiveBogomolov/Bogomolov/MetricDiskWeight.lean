import Bogomolov.MetricDiskLift

/-! Expression of the canonical metric near a regular point of a
curve as an analytic section with a smooth local weight. -/

open Set Filter Topology Module Metric MvPolynomial
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ a b, ⟪e a,e b⟫ = canonicalLevi H Q a b)
    {S : Set A} {g : ℂ → geoLie H.toKummerPresentation} {x : E}
    {q : geoLie H.toKummerPresentation → I → ℂ}
    {L : ℂ →ₗᵢ[ℝ] E} (hx : g 0 = e.symm x) (hg : AnalyticAt ℂ g 0)
    (hL : HasStrictFDerivAt (e ∘ g) L.toContinuousLinearMap 0)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), e (g z) ∈ geoPeriodicLift H e S)
    (hq : metricFrame P (geoExp H) q (g 0))
    (F : E → ℝ) (hF : ContDiff ℝ 2 F) (t : ℝ)

def metricCurveCurvature (S : Set A) (F : E → ℝ) (t : ℝ) (x : E) :=
  1 + t * (geoTangentialDiv H e S (∇ F) x / (2*Real.pi))

def metricDiskPotential (g : ℂ → geoLie H.toKummerPresentation)
    (q : geoLie H.toKummerPresentation → I → ℂ) (F : E → ℝ) (t : ℝ) (z : ℂ) :=
  Q.green complexValue (q (g z)) + t * F (e (g z))

omit [FiniteDimensional ℝ E] in
include hQ hg hq hF in
theorem metricDiskPotential_smooth : ContDiffAt ℝ 2 (metricDiskPotential H Q e g q F t) 0 := by
  have hc : ContDiffAt ℝ 2 (Q.green complexValue ∘ q) (g 0) :=
    (hq.green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)
  have h₁ : ContDiffAt ℝ 2 g 0 := hg.restrictScalars.contDiffAt
  have h₂ : ContDiff ℝ 2 (F ∘ e) := hF.comp e.toContinuousLinearEquiv.contDiff
  exact (hc.comp 0 h₁).add (contDiffAt_const.mul (h₂.contDiffAt.comp 0 h₁))

include hQ he hx hg hL hm hq hF in
theorem metricDiskPotential_levi (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hr : geoUniform H e x ∈ geoRegular P S) :
    leviPair (metricDiskPotential H Q e g q F t) 0 1 1 = metricCurveCurvature H e S F t x := by
  have hc : ContDiffAt ℝ 2 (Q.green complexValue ∘ q) (g 0) :=
    (hq.green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)
  have h₁ : ContDiffAt ℝ 2 g 0 := hg.restrictScalars.contDiffAt
  have h₂ : ContDiff ℝ 2 (F ∘ e) := hF.comp e.toContinuousLinearEquiv.contDiff
  have h₃ : ContDiffAt ℝ 2 ((F ∘ e) ∘ g) 0 := h₂.contDiffAt.comp 0 h₁
  rw [metricLevi_affine (hc.comp 0 h₁) h₃ (h := metricDiskPotential H Q e g q F t)
    (a := 1) (b := t) (c := 0) (Eventually.of_forall fun z => by simp [metricDiskPotential]),
    metricLevi_disc hg hc,canonicalLevi_frame H Q hQ hq,← he,
    metricDisk_tangent H e hg hL,real_inner_self_eq_norm_sq,L.norm_map,norm_one,
    one_pow,one_mul,metricDisk_test H e hx hg hL hm hs hd hr hF]
  rfl

omit [FiniteDimensional ℝ E] in
include hQ hg hq in
theorem metricDiskPotential_frame :
    ∀ᶠ z in 𝓝 0, ∀ (n : ℕ) (p : MvPolynomial I ℂ), p.IsHomogeneous n →
      AnalyticAt ℂ (fun w => eval (q (g w)) p) z ∧
      geoWeightedSection H Q e F t p n (e (g z)) =
        metricDiskSquare (metricDiskPotential H Q e g q F t) (fun w => eval (q (g w)) p) n z := by
  filter_upwards [hg.eventually_analyticAt,hg.continuousAt.tendsto.eventually hq.near]
    with z hz hz'
  intro n p hp
  have ht := hz'.valid Q hQ
  refine ⟨metric_analytic_poly (p := q ∘ g) (fun i => geo_analytic_coord (hz'.1.comp hz) i) p,?_⟩
  rw [geoWeightedSection,e.symm_apply_apply,metricLocalSection,
    hz'.class_eq H.toKummerPresentation ht.1,Q.sectionNorm_mk _ hp ht,metricDiskSquare,
    metricDiskPotential,QuarticLift.weight]
  change (‖eval (q (g z)) p‖ * _ * _)^2 = _
  rw [mul_assoc,mul_pow,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

end
end Bogomolov
