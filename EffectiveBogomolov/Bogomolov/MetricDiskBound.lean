import Bogomolov.MetricDisk

/-! A sharp upper bound for point evaluation, uniform over holomorphic
functions with a large tensor power of a smooth local weight. -/

open Set Filter Topology MeasureTheory Metric Real
namespace Bogomolov
noncomputable section

def metricDiskSquare (f : ℂ → ℝ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ‖g z‖^2 * Real.exp (-2 * (n:ℝ) * f z)

theorem metricDiskSquare_nonneg (f : ℂ → ℝ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    0 ≤ metricDiskSquare f g n z := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

variable {f J : ℂ → ℝ} {g : ℂ → ℂ} {R c j : ℝ} {n : ℕ}

theorem metricDiskSquare_continuous (hf : ContinuousOn f (closedBall 0 R))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (n : ℕ) :
    ContinuousOn (metricDiskSquare f g n) (closedBall 0 R) :=
  (hg.continuousOn.norm.pow 2).mul (continuousOn_const.mul hf).rexp

def metricDiskGaugeSection (f : ℂ → ℝ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  g z * Complex.exp (-(n:ℂ) * ((f 0:ℂ) + metricDiscGauge f z))

theorem metricDiskGaugeSection_analytic (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (f : ℂ → ℝ) (n : ℕ) : AnalyticOnNhd ℂ (metricDiskGaugeSection f g n) (closedBall 0 R) :=
  fun z hz => (hg z hz).fun_mul
    (analyticAt_const.fun_mul (analyticAt_const.fun_add (metricDiscGauge_analytic f z))).cexp

theorem metricDiskGaugeSection_norm (f : ℂ → ℝ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ‖metricDiskGaugeSection f g n z‖^2 =
      ‖g z‖^2 * Real.exp (-2 * (n:ℝ) * (f 0 + (metricDiscGauge f z).re)) := by
  rw [metricDiskGaugeSection,norm_mul,mul_pow,Complex.norm_exp,← Real.exp_natCast_mul]
  congr 2
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.natCast_re,
    Complex.natCast_im,Complex.add_re,Complex.ofReal_re]
  push_cast
  ring

theorem metricDiskGaugeSection_zero (f : ℂ → ℝ) (g : ℂ → ℂ) (n : ℕ) :
    ‖metricDiskGaugeSection f g n 0‖^2 = metricDiskSquare f g n 0 := by
  rw [metricDiskGaugeSection_norm,metricDiscGauge_zero,Complex.zero_re,add_zero]
  rfl

theorem metricDiskGaugeSection_le {z : ℂ}
    (hz : f z ≤ f 0 + (metricDiscGauge f z).re + c/2 * ‖z‖^2) (g : ℂ → ℂ) (n : ℕ) :
    Real.exp (-((n:ℝ)*c) * ‖z‖^2) * ‖metricDiskGaugeSection f g n z‖^2 ≤
      metricDiskSquare f g n z := by
  rw [metricDiskGaugeSection_norm,mul_left_comm,← Real.exp_add,metricDiskSquare]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) n)]

theorem metricDisk_integral_lower (hR : 0 < R) (hn : 0 < n) (hc : 0 < c)
    (hj : 0 ≤ j) (hf : ContinuousOn f (closedBall 0 R))
    (hJ : ContinuousOn J (closedBall 0 R)) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (h : ∀ z ∈ closedBall (0:ℂ) R, j ≤ J z ∧
      f z ≤ f 0 + (metricDiscGauge f z).re + c/2 * ‖z‖^2) :
    j * (π / ((n:ℝ)*c) * (1 - Real.exp (-((n:ℝ)*c) * R^2)) * metricDiskSquare f g n 0) ≤
      ∫ z in closedBall (0:ℂ) R, J z * metricDiskSquare f g n z := by
  let u := metricDiskGaugeSection f g n
  let w := fun r : ℝ => Real.exp (-((n:ℝ)*c) * r^2)
  have hw : Continuous w := by unfold w; fun_prop
  have hh := metricDiskGaugeSection_analytic hg f n
  have hs := metricPolar_submean hh hw (fun _ => (Real.exp_pos _).le)
  unfold w at hs
  rw [metricPolar_gaussian (mul_pos (Nat.cast_pos.mpr hn) hc) hR.le,
    metricDiskGaugeSection_zero] at hs
  apply (mul_le_mul_of_nonneg_left hs hj).trans
  rw [← integral_const_mul]
  apply setIntegral_mono_on _ _ measurableSet_closedBall
  · intro z hz
    have h' := h z hz
    exact (mul_le_mul_of_nonneg_left (metricDiskGaugeSection_le h'.2 g n) hj).trans
      (mul_le_mul_of_nonneg_right h'.1 (metricDiskSquare_nonneg _ _ _ _))
  · exact (continuousOn_const.mul
      ((hw.comp continuous_norm).continuousOn.mul (hh.continuousOn.norm.pow 2))).integrableOn_compact
      (isCompact_closedBall _ _)
  · exact (hJ.mul (metricDiskSquare_continuous hf hg n)).integrableOn_compact
      (isCompact_closedBall _ _)

theorem metricDisk_eventual_lower {C : ℝ} (hR : 0 < R) (hc : 0 < c)
    (h : c < C * j * π) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ C * (n:ℝ) *
      (j * (π / ((n:ℝ)*c) * (1 - Real.exp (-((n:ℝ)*c) * R^2)))) := by
  have h₀ : Tendsto (fun n : ℕ => Real.exp (-((n:ℝ)*c) * R^2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Tendsto.atBot_mul_const (by positivity)
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).const_mul (C*j*π/c)
  rw [sub_zero,mul_one] at h₁
  filter_upwards [h₁.eventually (lt_mem_nhds ((one_lt_div hc).mpr h)),eventually_gt_atTop 0]
    with n hn hn'
  refine le_trans (le_of_lt hn) (le_of_eq ?_)
  field_simp

theorem metricDisk_sharp {C : ℝ} (hC : 0 < C)
    (hf : ContDiffAt ℝ 2 f 0) (hJ : ∀ᶠ z in 𝓝 0, ContinuousAt J z)
    (hJ₀ : 0 < J 0) (h : leviPair f 0 1 1 < C * J 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ n : ℕ in atTop,
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 r) →
        metricDiskSquare f g n 0 ≤ C * (n:ℝ) *
          ∫ z in closedBall (0:ℂ) r, J z * metricDiskSquare f g n z := by
  obtain ⟨j,hj,hj'⟩ := exists_between (max_lt hJ₀ ((div_lt_iff₀' hC).mpr h))
  obtain ⟨hj₀,hj₁⟩ := max_lt_iff.mp hj
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt (by positivity : 0 < C*j*π)
    (show π * leviPair f 0 1 1 < C*j*π by
      rw [mul_comm π]
      exact mul_lt_mul_of_pos_right ((div_lt_iff₀' hC).mp hj₁) Real.pi_pos))
  obtain ⟨hc₀,hc₁⟩ := max_lt_iff.mp hc
  have ht := (show ContinuousAt J 0 from hJ.self_of_nhds).tendsto.eventually (lt_mem_nhds hj')
  have hs := (hf.eventually (by simp)).and (hJ.and (ht.and (metricDiscGauge_bound hf hc₁)))
  obtain ⟨R,hR,hR'⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨R,hR,fun r hr hr' => ?_⟩
  have hu := (closedBall_subset_closedBall (x := (0:ℂ)) hr').trans hR'
  filter_upwards [metricDisk_eventual_lower hr hc₀ hc',eventually_gt_atTop 0] with n hn hn'
  intro g hg
  have hi := metricDisk_integral_lower hr hn' hc₀ hj₀.le
    (continuousOn_of_forall_continuousAt fun z hz => (hu hz).1.continuousAt)
    (continuousOn_of_forall_continuousAt fun z hz => (hu hz).2.1)
    hg (fun z hz => ⟨(show j < J z from (hu hz).2.2.1).le,(hu hz).2.2.2⟩)
  apply le_trans (le_mul_of_one_le_left (metricDiskSquare_nonneg f g n 0) hn)
  rw [mul_assoc,mul_assoc j]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end
end Bogomolov
