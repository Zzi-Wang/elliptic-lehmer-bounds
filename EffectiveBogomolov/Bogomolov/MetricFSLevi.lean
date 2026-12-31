import Bogomolov.MetricFSRow

/-! Fubini--Study curvature of a nonzero holomorphic vector. The
calculation differentiates the gradient identity after clearing the
squared norm; the holomorphic second derivatives cancel. -/

open Filter Topology InnerProductSpace
open scoped ComplexInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {x : E}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {p : E → F}

def fsHermitian (z u v : F) : ℂ :=
  (⟪u,v⟫_ℂ * ⟪z,z⟫_ℂ - ⟪u,z⟫_ℂ * ⟪z,v⟫_ℂ) / ((Real.pi:ℂ) * ⟪z,z⟫_ℂ^2)

omit [FiniteDimensional ℝ E] in
theorem fs_potential_smooth (hp : AnalyticAt ℂ p x) (hn : p x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Real.log ‖p y‖) x :=
  ((hp.restrictScalars (𝕜 := ℝ)).contDiffAt.norm ℂ hn).log (norm_ne_zero_iff.mpr hn)

theorem metric_levi_fs (hp : AnalyticAt ℂ p x) (hn : p x ≠ 0) (u v : E) :
    hermitianLevi (fun y => Real.log ‖p y‖) x u v =
      fsHermitian (p x) (fderiv ℂ p x u) (fderiv ℂ p x v) := by
  let G := fun y => Real.log ‖p y‖
  let R := leviRow G u
  let N := fun y => ⟪p y,p y⟫_ℂ
  let T := fun y => fderiv ℂ p y u
  let c := ((2*Real.pi:ℝ):ℂ)
  have hG : ContDiffAt ℝ 2 G x := (fs_potential_smooth hp hn).of_le (by simp)
  have hR : DifferentiableAt ℝ R x :=
    (metricComplexRow u).differentiableAt.comp x
      ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hN : DifferentiableAt ℝ N x :=
    ((hp.differentiableAt.hasFDerivAt.restrictScalars ℝ).inner ℂ
      (hp.differentiableAt.hasFDerivAt.restrictScalars ℝ)).differentiableAt
  have hT : DifferentiableAt ℂ T x := hp.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
  have he : (fun y => c * (R y * N y)) =ᶠ[𝓝 x] (fun y => ⟪T y,p y⟫_ℂ) := by
    filter_upwards [hp.eventually_analyticAt,hp.continuousAt.eventually_ne hn] with y hy hy'
    exact metric_norm_log_clear hy.differentiableAt hy' u
  have hd := metricPartial_congr he v (Complex.I • v)
  have hRN : DifferentiableAt ℝ (fun y => R y * N y) x := hR.mul hN
  rw [metricPartial_leibniz (differentiableAt_const _) hRN,
    metricPartial_const,zero_mul,zero_add,metricPartial_leibniz hR hN,
    metric_inner_partial hT hp.differentiableAt] at hd
  change c * (metricPartial v (Complex.I • v) (leviRow G u) x * ⟪p x,p x⟫_ℂ +
    R x * metricPartial v (Complex.I • v) (fun y => ⟪p y,p y⟫_ℂ) x) = _ at hd
  rw [leviRow_partial hG,metric_inner_partial hp.differentiableAt hp.differentiableAt] at hd
  have hr : c * (R x * ⟪p x,p x⟫_ℂ) = ⟪T x,p x⟫_ℂ := he.self_of_nhds
  have hc : c = 2 * (Real.pi:ℂ) := by simp [c]
  rw [hc] at hd hr
  have hn' : ⟪p x,p x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hn
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change hermitianLevi G x u v = fsHermitian (p x) (T x) (fderiv ℂ p x v)
  rw [fsHermitian,eq_div_iff (mul_ne_zero hπ (pow_ne_zero _ hn'))]
  linear_combination (⟪p x,p x⟫_ℂ/2) * hd - ⟪p x,fderiv ℂ p x v⟫_ℂ * hr

omit [CompleteSpace F] in
theorem fsHermitian_scale (a : ℂ) (ha : a ≠ 0) (z u v : F) :
    fsHermitian (a • z) (a • u) (a • v) = fsHermitian z u v := by
  by_cases h : z = 0
  · simp [h,fsHermitian]
  have hz : ⟪z,z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h
  have hc := (map_ne_zero (starRingEnd ℂ)).mpr ha
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [fsHermitian,inner_smul_left,inner_smul_right]
  field_simp


omit [CompleteSpace F] in
theorem fsHermitian_vertical (a b : ℂ) (z u v : F) :
    fsHermitian z (u + a • z) (v + b • z) = fsHermitian z u v := by
  simp only [fsHermitian,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  ring

omit [CompleteSpace F] in
theorem fsHermitian_conj (z u v : F) :
    starRingEnd ℂ (fsHermitian z u v) = fsHermitian z v u := by
  simp only [fsHermitian,map_div₀,map_sub,map_mul,inner_conj_symm,map_pow,Complex.conj_ofReal]
  ring

end
end Bogomolov
