import Bogomolov.GeoTanLiftReal

/-! Local metric comparison with an affine projective-coordinate
chart of the complex group. Injectivity of the differential follows
by translation to the origin and the analytic logarithm. -/
namespace Bogomolov
open Set Filter Topology Module Metric
open scoped NNReal
noncomputable section

theorem geo_bilipschitz_on {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} {L : E →L[ℝ] W} {x : E} (hf : HasStrictFDerivAt f L x)
    (hi : Function.Injective L) :
    ∃ (K B : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ 0 < K ∧ 0 < B ∧
      LipschitzOnWith B f U ∧ ∀ y ∈ U, ∀ z ∈ U, dist y z ≤ K * dist (f y) (f z) := by
  obtain ⟨c,hc,hd⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  let k := ((2:ℝ≥0) * c)⁻¹
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨U,hU,ha⟩ := hf.approximates_deriv_on_nhds (Or.inr hk)
  refine ⟨2*c,‖L‖₊+k,U,hU,by positivity,add_pos_of_nonneg_of_pos (by positivity) hk,
    LipschitzOnWith.of_dist_le_mul (fun y hy z hz => ha.lipschitzWith.dist_le_mul ⟨y,hy⟩ ⟨z,hz⟩),
    fun y hy z hz => ?_⟩
  have h := ha y hy z hz
  have h₁ : dist y z ≤ c * ‖L (y-z)‖ := by
    rw [dist_eq_norm]
    exact hd.le_mul_norm (map_zero _) _
  have h₂ := norm_sub_norm_le (L (y-z)) (f y - f z)
  rw [norm_sub_rev (L (y-z))] at h₂
  have h₃ : ‖L (y-z)‖ ≤ ‖f y-f z‖ + k * ‖y-z‖ := by linarith
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have he : (c:ℝ) * k = 1/2 := by
    have hc' : 0 < (c:ℝ) := hc
    simp only [k,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat]
    field_simp
  rw [mul_add,← mul_assoc,he,← dist_eq_norm,← dist_eq_norm] at h₄
  rw [NNReal.coe_mul,NNReal.coe_ofNat]
  linarith

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)

def geoExpRep (a : geoLie D.toKummerPresentation) :=
  geoRep D.toKummerPresentation (geoExp D a) ∘ geoExp D

theorem geoExpRep_analytic (a : geoLie D.toKummerPresentation) :
    AnalyticAt ℂ (geoExpRep D a) a :=
  (geoExp_holomorphic D a).normalized _ (D.entry_ne _)

theorem geoExpRep_injective (a : geoLie D.toKummerPresentation) :
    Function.Injective (fderiv ℂ (geoExpRep D a) a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let L := fun t : ℂ => a + t • w
  have hL : L 0 = a := by simp [L]
  have hd : HasDerivAt L w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const w).const_add a
  let q := geoExp D ∘ L
  let p := geoExpRep D a ∘ L
  have h₀ : p 0 = P (geoExp D a) := by
    simp only [p,geoExpRep,Function.comp_apply,hL,geoRep_self]
  have hq : q 0 = geoExp D a := by simp only [q,Function.comp_apply,hL]
  have hp : HasDerivAt p 0 0 := by
    have h := (geoExpRep_analytic D a).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hd hL.symm
    rw [hw] at h
    exact h
  have he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, p t = b • P (q t) :=
    Eventually.of_forall fun t =>
      ⟨P (geoExp D a) (D.entry (geoExp D a)) / P (q t) (D.entry (geoExp D a)),rfl⟩
  have hz := geoLog_shift_derivative D h₀ hp hq he (u := 0) (map_zero _)
  have hv : HasDerivAt (fun t : ℂ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const w
  apply hv.unique
  refine hz.congr_of_eventuallyEq ?_
  have ht := hv.continuousAt.tendsto
  rw [zero_smul] at ht
  filter_upwards [ht.eventually (geoLog_exp D)] with t h
  simp only [q,L,Function.comp_apply,map_add,add_sub_cancel_left,h]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)

def geoLocalRep (a : E) := geoRep D.toKummerPresentation (geoUniform D e a) ∘ geoUniform D e

omit [FiniteDimensional ℝ E] in
theorem geoLocalRep_center (a : E) : geoLocalRep D e a a = P (geoUniform D e a) :=
  geoRep_self _ _

theorem geoLocalRep_metric (a : E) :
    ∃ (K B : ℝ≥0) (U : Set E), U ∈ 𝓝 a ∧ 0 < K ∧ 0 < B ∧
      LipschitzOnWith B (geoLocalRep D e a) U ∧
      ∀ y ∈ U, ∀ z ∈ U, dist y z ≤ K * dist (geoLocalRep D e a y) (geoLocalRep D e a z) := by
  let T := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (geoExpRep_analytic D (T a)).hasStrictFDerivAt.restrictScalars ℝ
  exact geo_bilipschitz_on (h.comp a T.hasStrictFDerivAt)
    ((geoExpRep_injective D (T a)).comp e.symm.injective)

theorem geoLocalRep_eventually (a : E) :
    ∀ᶠ y in 𝓝 a, P (geoUniform D e y) (D.entry (geoUniform D e a)) ≠ 0 ∧
      geoLocalRep D e a y (D.entry (geoUniform D e a)) =
        P (geoUniform D e a) (D.entry (geoUniform D e a)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ geoLocalRep D e a y = c • P (geoUniform D e y) := by
  let _ := geoTopology D.toKummerPresentation
  exact ((geoUniform_continuous D e).continuousAt (x := a)).tendsto.eventually
    (geoRep_eventually D.toKummerPresentation _)

end
end Bogomolov