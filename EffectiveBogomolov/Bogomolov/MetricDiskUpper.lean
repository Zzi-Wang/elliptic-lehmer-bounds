import Bogomolov.MetricDiskIntegral

/-! Sharp one-point bound for the weighted Bergman kernel on every
regular point of an integral curve. The cutoff in degree may depend on
the point, but applies to all sections in each degree. -/

open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ a b, ⟪e a,e b⟫ = canonicalLevi H Q a b)
    {S : Set A} (hs : IntegralProper P S) (hd : dimension P S = 1)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) (t : ℝ)

include hQ he hs hd hF hp in
theorem metricCurve_pointwise_upper {x : E}
    (hr : geoUniform H e x ∈ geoRegular P S)
    {C : ℝ} (hC : 0 < C) (hc : metricCurveCurvature H e S F t x < C) :
    ∀ᶠ n : ℕ in atTop, ∀ p : MvPolynomial I ℂ, p.IsHomogeneous n →
      geoWeightedSection H Q e F t p n x ≤ C * (n:ℝ) *
      ∫ y in geoCell H e, geoWeightedSection H Q e F t p n y ∂geoCycleMeasure H e S := by
  have he' : GeoHermitian H.toKummerPresentation e := by
    intro v
    rw [← canonicalRotation_apply H Q e he,LinearIsometryEquiv.norm_map]
  obtain ⟨g,L,hx,hg,hL,hm⟩ := metricCurve_disc H e he' hs hd hr
  obtain ⟨q,hq⟩ := geoExp_holomorphic H (g 0)
  change metricFrame P (geoExp H) q (g 0) at hq
  let γ := e ∘ g
  let f := metricDiskPotential H Q e g q F t
  have hγ : AnalyticAt ℝ γ 0 := (e.toContinuousLinearEquiv.analyticAt _).comp hg.restrictScalars
  have hj : ∀ᶠ z in 𝓝 0, ContinuousAt (areaFactor γ) z :=
    hγ.eventually_analyticAt.mono fun _ hz => geo_areaFactor_continuousAt hz.contDiffAt
  have hj₀ : areaFactor γ 0 = 1 := metricDisk_area hL
  have hf : ContDiffAt ℝ 2 f 0 := metricDiskPotential_smooth H Q hQ e hg hq F hF t
  have hlevi : leviPair f 0 1 1 < C * areaFactor γ 0 := by
    rw [hj₀,mul_one]
    exact (metricDiskPotential_levi H Q hQ e he hx hg hL hm hq F hF t hs hd hr).trans_lt hc
  obtain ⟨R,hR,hb⟩ := metricDisk_sharp hC hf hj (by rw [hj₀]; exact one_pos) hlevi
  obtain ⟨V,hV,hV'⟩ := metricDisk_lifted_integral H e hs hd hγ hL hm
  have hw := metricDiskPotential_frame H Q hQ e hg hq F t
  obtain ⟨r,hr',hu⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds (0:ℂ) hR) (inter_mem hV hw))
  have hrR : r ≤ R := by
    have h := (hu (show (r:ℂ) ∈ closedBall (0:ℂ) r by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr'])).1
    rwa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr'] at h
  filter_upwards [hb r hr' hrR] with n hn
  intro p hpn
  let w := geoWeightedSection H Q e F t p n
  let k := fun z => eval (q (g z)) p
  have h₀ : γ 0 = x := by rw [show γ 0 = e (g 0) from rfl,hx,e.apply_symm_apply]
  have hh (z) (hz : z ∈ closedBall (0:ℂ) r) :
      AnalyticAt ℂ k z ∧ w (γ z) = metricDiskSquare f k n z := (hu hz).2.2 n p hpn
  have hs₀ : w x = metricDiskSquare f k n 0 := h₀ ▸ (hh 0 (mem_closedBall_self hr'.le)).2
  refine le_trans (hs₀.le.trans (hn k (fun z hz => (hh z hz).1)))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hc' : Continuous w := (geoWeightedSection_smooth H Q hQ e F t hpn hF).continuous
  apply le_trans _ (hV' r (fun _ hz => (hu hz).2.1) w hc' (fun _ => sq_nonneg _)
    (geoWeightedSection_periodic H Q e F t p n hp))
  exact le_of_eq (setIntegral_congr_fun measurableSet_closedBall
    (fun z hz => congrArg (areaFactor γ z * ·) (hh z hz).2.symm))

end
end Bogomolov
