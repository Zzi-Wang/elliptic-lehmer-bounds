import Bogomolov.MetricCoordinates
import Bogomolov.GeoTanMeanValue

/-! Squared norms of sections for a smooth real perturbation of the
canonical metric. Squaring removes the loss of differentiability at
zeros of the section. -/
namespace Bogomolov
open Set Module Filter Topology MvPolynomial
open scoped ContDiff
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {m n : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) {p : MvPolynomial I ℂ}

include hQ in
theorem geo_section_sq_smooth (hp : p.IsHomogeneous n) :
    ContDiff ℝ ∞ (fun z => (metricLocalSection H Q p n z)^2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  obtain ⟨q,hq⟩ := geoExp_holomorphic H a
  change metricFrame P (geoExp H) q a at hq
  have ha : AnalyticAt ℂ (fun z => eval (q z) p) a :=
    metric_analytic_poly (p := q) (fun i => geo_analytic_coord hq.1 i) p
  have hv := hq.green_smooth H Q hQ (metricOriginFrame_spec H)
  have hu : ContDiffAt ℝ ∞ (fun z => ‖eval (q z) p‖^2 *
      (Real.exp (-(Q.green complexValue (q z)))^n)^2) a :=
    ((ha.restrictScalars (𝕜 := ℝ)).contDiffAt.norm_sq ℂ).mul ((hv.neg.exp.pow n).pow 2)
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hq.near] with z hz
  have ht := hz.valid Q hQ
  rw [metricLocalSection,hz.class_eq H.toKummerPresentation ht.1,Q.sectionNorm_mk _ hp ht,mul_pow]
  rfl

include hQ in
theorem geo_section_nonzero (hp : p.IsHomogeneous n) {a : polarizationSpace H}
    (ha : eval (P (geoExp H a)) p ≠ 0) : 0 < metricLocalSection H Q p n a := by
  have ht := Q.valid_of_represents hQ (geoExp H a)
  rw [metricLocalSection,geoClass,Q.sectionNorm_mk _ hp ht]
  exact mul_pos (norm_pos_iff.mpr ha) (pow_pos (Q.weight_pos _ _) _)

include hQ in
theorem geo_section_zero (hp : p.IsHomogeneous n) {a : polarizationSpace H}
    (ha : eval (P (geoExp H a)) p = 0) : metricLocalSection H Q p n a = 0 := by
  have ht := Q.valid_of_represents hQ (geoExp H a)
  rw [metricLocalSection,geoClass,Q.sectionNorm_mk _ hp ht,ha,map_zero,zero_mul]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : polarizationSpace H ≃ₗ[ℝ] E) (F : E → ℝ) (t : ℝ)

def geoWeightedSection (p : MvPolynomial I ℂ) (n : ℕ) (x : E) :=
  (metricLocalSection H Q p n (e.symm x) * Real.exp (-(n:ℝ)*t*F x))^2

include hQ in
theorem geoWeightedSection_smooth (hp : p.IsHomogeneous n) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (geoWeightedSection H Q e F t p n) := by
  have hm := (geo_section_sq_smooth H Q hQ hp).comp e.symm.toContinuousLinearEquiv.contDiff
  have hx : ContDiff ℝ 2 (fun x => Real.exp (-(n:ℝ)*t*F x)) :=
    (contDiff_const.mul hF).exp
  unfold geoWeightedSection
  simp only [mul_pow]
  exact (hm.of_le (by simp)).mul (hx.pow 2)

omit [FiniteDimensional ℝ E] in
theorem geoWeightedSection_periodic (p : MvPolynomial I ℂ) (n : ℕ)
    (hF : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)
    (g : E) (hg : g ∈ geoPeriods H e) (x : E) :
    geoWeightedSection H Q e F t p n (g+x) = geoWeightedSection H Q e F t p n x := by
  have he : geoExp H (e.symm g) = 0 := hg
  rw [geoWeightedSection,geoWeightedSection,metricLocalSection,metricLocalSection,
    map_add,map_add,he,zero_add,hF g hg]

def geoWeightLog (p : MvPolynomial I ℂ) (n : ℕ) (x : E) :=
  (-2:ℝ) * (metricPotential H Q p n (e.symm x) + ((n:ℝ)*t)*F x)

include hQ in
theorem geoWeightedSection_exp (hp : p.IsHomogeneous n) {x : E}
    (hx : eval (P (geoUniform H e x)) p ≠ 0) :
    geoWeightedSection H Q e F t p n =ᶠ[𝓝 x] Real.exp ∘ geoWeightLog H Q e F t p n := by
  let _ := geoTopology H.toKummerPresentation
  have hs := (geo_basic_open H.toKummerPresentation hp).preimage (geoUniform_continuous H e)
  filter_upwards [hs.mem_nhds hx] with y hy
  have h := geo_section_nonzero H Q hQ hp (a := e.symm y) hy
  rw [geoWeightedSection,Function.comp_apply,geoWeightLog,metricPotential,
    show ∀ a : ℝ, -2 * (-a + (n:ℝ)*t*F y) = (2:ℕ) * (a + -(n:ℝ)*t*F y) by
      intro; push_cast; ring,Real.exp_natCast_mul,Real.exp_add,Real.exp_log h]

end
end Bogomolov