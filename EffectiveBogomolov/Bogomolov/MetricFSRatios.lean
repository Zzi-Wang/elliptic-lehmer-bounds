import Bogomolov.MetricFSChart

/-! The affine Gaussian chart and the homogeneous formula for
Fubini--Study curvature agree for an arbitrary system of homogeneous
sections. The distinguished coordinate can be chosen separately at
each point. -/

open MvPolynomial Filter Topology InnerProductSpace
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {I A J κ : Type*} {m d : ℕ} [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → ℂ} (H : PolarizedModel P)
    (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ) (r : Option κ ≃ J)
    (hp : ∀ j, (p j).IsHomogeneous d) (hQ : Q.represents P)

def fsRatios (r : Option κ ≃ J) (z : J → ℂ) (k : κ) :=
  z (r (some k)) / z (r none)

def fsSystemChart (x : polarizationSpace H) :=
  fsRatios r (formsEval p (P (geoExp H x)))

variable {x : polarizationSpace H}

include hp in
theorem fsSystemChart_analytic [Fintype κ]
    (hn : eval (P (geoExp H x)) (p (r none)) ≠ 0) :
    AnalyticAt ℂ (fsSystemChart H p r) x := by
  obtain ⟨a,ha,he⟩ := geoExp_holomorphic H x
  have hu (j) := metric_analytic_poly (p := a) (fun i => geo_analytic_coord ha i) (p j)
  have hv : eval (a x) (p (r none)) ≠ 0 := by
    obtain ⟨c,hc,he'⟩ := he.self_of_nhds
    rw [he',(hp _).eval_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hn
  apply (analyticAt_pi_iff (f := fun k y => fsSystemChart H p r y k)).mpr
  intro k
  apply ((hu (r (some k))).fun_div (hu (r none)) hv).congr
  filter_upwards [he] with z hz
  obtain ⟨c,hc,hz⟩ := hz
  rw [hz,(hp _).eval_smul,(hp _).eval_smul,mul_div_mul_left _ _ (pow_ne_zero _ hc)]
  rfl

variable [Fintype J] [Fintype κ]

include hp hQ in
theorem fsDifference_chart
    (hn : eval (P (geoExp H x)) (p (r none)) ≠ 0) :
    fsDifference H Q p d x =
      Real.log (chartRadius (fsSystemChart H p r x)) -
        metricPotential H Q (p (r none)) d x := by
  let w := fun j => metricLocalSection H Q (p j) d x
  let z := fsSystemChart H p r x
  have h₀ : 0 < w (r none) := (metricLocalSection_nonzero H Q hQ (hp _) x).mpr hn
  have he (k : κ) : w (r (some k)) = w (r none) * ‖z k‖ := by
    unfold w z fsSystemChart fsRatios formsEval
    rw [metricLocalSection_eq H Q hQ (hp _),metricLocalSection_eq H Q hQ (hp _),norm_div]
    have ht := norm_ne_zero_iff.mpr hn
    field_simp
  have h : (∑ j, w j ^ 2) = (w (r none) * chartRadius z)^2 := by
    rw [← r.sum_comp (fun j => w j ^ 2),Fintype.sum_option,mul_pow,chartRadius_sq,
      mul_add,mul_one,Finset.mul_sum]
    simp only [he,mul_pow]
  change Real.log (∑ j, w j ^ 2) / 2 =
    Real.log (chartRadius z) - -Real.log (w (r none))
  rw [h,Real.log_pow,Real.log_mul h₀.ne' (chartRadius_pos z).ne']
  push_cast
  ring

omit [Fintype J] [Fintype κ] in
theorem metricPotential_hermitian (hQ : Q.represents P) {s : MvPolynomial I ℂ}
    (hs : s.IsHomogeneous d) (hn : eval (P (geoExp H x)) s ≠ 0)
    (u v : polarizationSpace H) :
    hermitianLevi (metricPotential H Q s d) x u v = (d:ℂ) * metricHermitian H Q u v := by
  unfold hermitianLevi metricHermitian metricOmega
  rw [metricPotential_levi H Q hQ hs hn,metricPotential_levi H Q hQ hs hn]
  apply Complex.ext <;> simp

include hp hQ in
theorem systemCurvature_chart
    (hn : eval (P (geoExp H x)) (p (r none)) ≠ 0) (u v : polarizationSpace H) :
    let z := fsSystemChart H p r
    systemCurvature H Q p d x u v =
      fsPair (z x) (fderiv ℂ z x u) (fderiv ℂ z x v) := by
  have ha := fsSystemChart_analytic H p r hp hn
  have hb := (fsChart_log_smooth ha).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hc := (metricPotential_smooth H Q hQ (hp _) hn).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have he : ∀ᶠ y in 𝓝 x, fsDifference H Q p d y =
      Real.log (chartRadius (fsSystemChart H p r y)) -
      1 * metricPotential H Q (p (r none)) d y := by
    filter_upwards [metric_nonzero_near H (hp _) hn] with y hy
    rw [one_mul,fsDifference_chart H Q p r hp hQ hy]
  dsimp only
  rw [systemCurvature,hermitianLevi_change hb hc he,fsChart_log_levi ha,
    metricPotential_hermitian H Q hQ (hp _) hn,Complex.ofReal_one,one_mul,add_sub_cancel]

end
end Bogomolov
