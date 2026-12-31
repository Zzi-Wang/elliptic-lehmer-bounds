import Bogomolov.MetricLeviChange

/-! A base-point-free homogeneous linear system of degree d on the
projective group. The difference between its Fubini--Study potential
and d times the canonical potential is a global smooth periodic
function on the covering space. -/

open Filter Topology MvPolynomial Matrix
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {I J A : Type*} [Fintype I] [Fintype J] [AddCommGroup A]
    {P : A → I → ℂ} {m d : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (p : J → MvPolynomial I ℂ)

def metricSystemVector (p : J → MvPolynomial I ℂ) (x : I → ℂ) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (formsEval p x)

omit [Fintype I] [Fintype J] in
theorem metricSystemVector_ne {x : I → ℂ} (hx : formsEval p x ≠ 0) :
    metricSystemVector p x ≠ 0 :=
  fun h => hx (congrArg WithLp.ofLp h)

theorem metricSystemVector_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {a : E → I → ℂ} (ha : AnalyticAt ℂ a x) :
    AnalyticAt ℂ (metricSystemVector p ∘ a) x := by
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm
  have h : AnalyticAt ℂ (formsEval p ∘ a) x :=
    (analyticAt_pi_iff (f := fun j y => eval (a y) (p j))).mpr fun j =>
      metric_analytic_poly (p := a) (fun i => geo_analytic_coord ha i) (p j)
  exact (L.analyticAt _).comp h

variable [DecidableEq I]

def fsDifference (d : ℕ) (x : polarizationSpace H) :=
  Real.log (∑ j, metricLocalSection H Q (p j) d x ^ 2) / 2

theorem fsDifference_periodic (d : ℕ) (u : polarizationSpace H)
    (hu : u ∈ (geoExp H).ker) (x : polarizationSpace H) :
    fsDifference H Q p d (u+x) = fsDifference H Q p d x := by
  unfold fsDifference metricLocalSection
  rw [map_add,show geoExp H u = 0 from hu,zero_add]

variable (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (hQ : Q.represents P) {x : polarizationSpace H} {a : polarizationSpace H → I → ℂ}

include hp hn in
omit [Fintype J] in
theorem metricSystemVector_frame_ne (ha : metricFrame P (geoExp H) a x) :
    metricSystemVector p (a x) ≠ 0 := by
  apply metricSystemVector_ne
  obtain ⟨c,hc,he⟩ := ha.2.self_of_nhds
  rw [he,formsEval_scale hp]
  exact smul_ne_zero (pow_ne_zero _ hc) (hn _)

include hp hn hQ

theorem fsDifference_frame (ha : metricFrame P (geoExp H) a x) :
    fsDifference H Q p d x =
      Real.log ‖metricSystemVector p (a x)‖ - d * Q.green complexValue (a x) := by
  have hv := ha.valid Q hQ
  have h (j : J) : metricLocalSection H Q (p j) d x =
      ‖metricSystemVector p (a x) j‖ * Q.weight complexValue (a x) ^ d := by
    rw [metricLocalSection,ha.class_eq H.toKummerPresentation hv.1,
      Q.sectionNorm_mk complexValue (hp j) hv]
    rfl
  have he : (∑ j, metricLocalSection H Q (p j) d x ^ 2) =
      ‖metricSystemVector p (a x)‖^2 * (Q.weight complexValue (a x)^d)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h,mul_pow]
  rw [fsDifference,he,Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (metricSystemVector_frame_ne H p hp hn ha)))
    (pow_ne_zero _ (pow_ne_zero _ (Q.weight_pos _ _).ne')),
    Real.log_pow,Real.log_pow,Real.log_pow,QuarticLift.weight,Real.log_exp]
  push_cast
  ring

theorem fsDifference_smooth : ContDiff ℝ ∞ (fsDifference H Q p d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨a,ha⟩ := geoExp_holomorphic H y
  change metricFrame P (geoExp H) a y at ha
  have hf := fs_potential_smooth (metricSystemVector_analytic p ha.1)
    (metricSystemVector_frame_ne H p hp hn ha)
  have hg := ha.green_smooth H Q hQ (metricOriginFrame_spec H)
  apply (hf.sub ((contDiffAt_const (c := (d:ℝ))).mul hg)).congr_of_eventuallyEq
  exact ha.near.mono fun _ hz => fsDifference_frame H Q p hp hn hQ hz

def systemCurvature (d : ℕ) (x u v : polarizationSpace H) :=
  (d:ℂ) * metricHermitian H Q u v + hermitianLevi (fsDifference H Q p d) x u v

theorem systemCurvature_frame (ha : metricFrame P (geoExp H) a x)
    (u v : polarizationSpace H) :
    let z := metricSystemVector p ∘ a
    systemCurvature H Q p d x u v =
      fsHermitian (z x) (fderiv ℂ z x u) (fderiv ℂ z x v) := by
  have hz := metricSystemVector_analytic p ha.1
  have hn' := metricSystemVector_frame_ne H p hp hn ha
  have hf := (fs_potential_smooth hz hn').of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hg := (ha.green_smooth H Q hQ (metricOriginFrame_spec H)).of_le
    (by simp : (2:ℕ∞ω) ≤ ∞)
  have he : ∀ᶠ y in 𝓝 x, fsDifference H Q p d y =
      Real.log ‖(metricSystemVector p ∘ a) y‖ - d * (Q.green complexValue ∘ a) y :=
    ha.near.mono fun _ hy => fsDifference_frame H Q p hp hn hQ hy
  have hi : hermitianLevi (Q.green complexValue ∘ a) x u v = metricHermitian H Q u v := by
    unfold hermitianLevi metricHermitian metricOmega
    rw [canonicalLevi_frame H Q hQ ha,canonicalLevi_frame H Q hQ ha]
  rw [systemCurvature,hermitianLevi_change hf hg he,metric_levi_fs hz hn',hi,
    Complex.ofReal_natCast,add_sub_cancel]

end
end Bogomolov
