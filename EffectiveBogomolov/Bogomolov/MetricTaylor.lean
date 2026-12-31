import Bogomolov.MetricLevi

/-! Local second-order control of smooth weights. In complex dimension
one, a holomorphic quadratic gauge removes the affine and harmonic
terms so that only the Levi coefficient remains. -/

open Set Filter Topology Metric
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem metricTaylor_estimate {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 0, |f z - f 0 - fderiv ℝ f 0 z - fderiv ℝ (fderiv ℝ f) 0 z z / 2| ≤
      ε * ‖z‖^2 := by
  let A := fderiv ℝ f 0
  let B := fderiv ℝ (fderiv ℝ f) 0
  have h₀ := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ 2 f v ∧ ‖fderiv ℝ f v - A - B v‖ ≤ ε*‖v‖ := by
    simpa only [sub_zero] using (hf.eventually (by simp)).and (h₀.isLittleO.def hε)
  obtain ⟨δ,hδ,hδ'⟩ := nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [closedBall_mem_nhds (0:E) hδ] with z hz
  have hs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖s • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hm (s : ℝ) (ht : s ∈ Icc (0:ℝ) 1) : s • z ∈ closedBall (0:E) δ := by
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    exact (hs s ht).trans hz
  let g := fun s : ℝ => f (s • z) - s * A z - s^2 * (B z z / 2)
  let g' := fun s : ℝ => fderiv ℝ f (s • z) z - A z - s * B z z
  have hd (s) (ht : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt g (g' s) (Icc 0 1) s := by
    have ha : HasDerivAt (fun t : ℝ => t • z) z s := by
      simpa using (hasDerivAt_id' s).smul_const z
    have hv := ((hδ' (hm s ht)).1.differentiableAt (by simp)).hasFDerivAt
    have hd' := hv.comp_hasDerivAt s ha
    apply HasDerivAt.hasDerivWithinAt
    refine ((hd'.sub ((hasDerivAt_id' s).mul_const (A z))).sub
      (((hasDerivAt_id' s).pow 2).mul_const (B z z / 2))).congr_deriv ?_
    dsimp [g']
    ring
  have hb (s) (ht : s ∈ Ico (0:ℝ) 1) : ‖g' s‖ ≤ ε * ‖z‖^2 := by
    have ht' : s ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hq := (hδ' (hm s ht')).2
    have he : g' s = (fderiv ℝ f (s • z) - A - B (s • z)) z := by
      rw [map_smul]
      rfl
    rw [he,pow_two,← mul_assoc]
    exact ContinuousLinearMap.le_of_opNorm_le _
      (hq.trans (mul_le_mul_of_nonneg_left (hs s ht') hε.le)) _
  have hv := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa only [g,one_smul,one_mul,one_pow,zero_smul,zero_mul,zero_pow
    (by decide : (2:ℕ) ≠ 0),sub_zero,Real.norm_eq_abs,sub_right_comm _ (f 0),A,B] using hv

def metricDiscGauge (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  let A := fderiv ℝ f 0
  let B := fderiv ℝ (fderiv ℝ f) 0
  ⟨A 1,-A Complex.I⟩ * z +
    ⟨(B 1 1 - B Complex.I Complex.I)/4,-(B 1 Complex.I + B Complex.I 1)/4⟩ * z^2

theorem metricDiscGauge_zero (f : ℂ → ℝ) : metricDiscGauge f 0 = 0 := by
  simp [metricDiscGauge]

theorem metricDiscGauge_analytic (f : ℂ → ℝ) (z : ℂ) :
    AnalyticAt ℂ (metricDiscGauge f) z :=
  (analyticAt_const.fun_mul analyticAt_id).fun_add
    (analyticAt_const.fun_mul (analyticAt_id.pow 2))

theorem metricDiscGauge_split (f : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ f 0 z + fderiv ℝ (fderiv ℝ f) 0 z z / 2 =
      (metricDiscGauge f z).re + Real.pi * leviPair f 0 1 1 / 2 * ‖z‖^2 := by
  let A := fderiv ℝ f 0
  let B := fderiv ℝ (fderiv ℝ f) 0
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have ha : A z = z.re*A 1 + z.im*A Complex.I := by
    conv_lhs => rw [he]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hb : B z z = z.re*(z.re * B 1 1 + z.im * B 1 Complex.I) +
      z.im*(z.re * B Complex.I 1 + z.im * B Complex.I Complex.I) := by
    conv_lhs => rw [he]
    rw [map_add B,map_smul B,map_smul B]
    change z.re * B 1 _ + z.im * B Complex.I _ = _
    simp only [map_add,map_smul,smul_eq_mul]
  change A z + B z z / 2 = _
  rw [ha,hb,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [A,B,leviPair,metricDiscGauge,Complex.add_re,Complex.mul_re,Complex.mul_im,
    smul_eq_mul,mul_one,pow_two]
  field_simp
  ring

theorem metricDiscGauge_bound {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    {c : ℝ} (hc : Real.pi * leviPair f 0 1 1 < c) :
    ∀ᶠ z in 𝓝 0, f z ≤ f 0 + (metricDiscGauge f z).re + c/2 * ‖z‖^2 := by
  let ε := (c - Real.pi * leviPair f 0 1 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hc)
  filter_upwards [metricTaylor_estimate hf hε] with z hz
  have h := (abs_le.mp hz).2
  unfold ε at h
  linarith [metricDiscGauge_split f z]

end
end Bogomolov
