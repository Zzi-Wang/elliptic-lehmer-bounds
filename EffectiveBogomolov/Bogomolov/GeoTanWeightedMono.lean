import Bogomolov.GeoTanWeightedRadial
import Bogomolov.BallMonotonicity

/-! Weighted radial averages with the exponential correction are
monotone. The lower density bound at the centre, including singular
points, therefore bounds the value of the weight. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ} {c s M : ℝ}
    {w : E → ℝ} {T : E → Fin (2*d) → E}

theorem geo_exponential_antitone {f g : ℝ → ℝ}
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (h : ∀ s, 0 < s → g s ≤ M / (4*s^2) * f s) :
    AntitoneOn (fun s => Real.exp (M / (4*s)) * f s) (Ioi (0:ℝ)) := by
  have hf (s) (hs : 0 < s) :
      HasDerivAt (fun t => Real.exp (M/(4*t)) * f t)
        (Real.exp (M/(4*s)) * (g s - M/(4*s^2)*f s)) s := by
    have h₁ := ((hasDerivAt_const s M).div ((hasDerivAt_id' s).const_mul 4)
      (by dsimp; positivity)).exp.fun_mul (hd s hs)
    exact h₁.congr_deriv (by simp only [Pi.div_apply]; field_simp; ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun a ha => (hf a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hf a (interior_subset ha)).differentiableAt.differentiableWithinAt) ?_
  intro a ha
  have hp : 0 < a := interior_subset ha
  rw [(hf a hp).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (h a hp))

theorem Stationary.weighted_antitone (h : Stationary σ T) (z : E) (hc : c < 1)
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hM : 0 ≤ M) (hl : ∀ᵐ x ∂σ, -(M * w x) ≤ geoTangentLap T w x) :
    AntitoneOn (fun s => Real.exp (M/(4*s)) * ∫ x, w x * radial d z c s x ∂σ) (Ioi (0:ℝ)) :=
  geo_exponential_antitone
    (fun _ hs => (geo_weighted_radial_deriv z hc hs hw.continuous hp d).2.2)
    (fun _ hs => h.weighted_rate z hc hs hw hp hM hl)

theorem geo_weighted_small_ball (z : E) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) {r : ℝ}
    (_hr : 0 < r) (hs : 0 < s) (he : s*r^2 ≤ 1/2)
    (h : ∀ x ∈ ball z r, w z / 2 ≤ w x) :
    w z / 2 * s^d * σ.real (ball z r) ≤ ∫ x, w x * radial d z (1/2) s x ∂σ := by
  have hc : (1:ℝ)/2 < 1 := by norm_num
  rw [mul_comm _ (σ.real _),← smul_eq_mul,← integral_indicator_const _ measurableSet_ball]
  refine integral_mono ((integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_ne_top))
    (geo_weighted_radial_deriv z hc hs hw hp d).2.1 (fun x => ?_)
  by_cases hx : x ∈ ball z r
  · have hd : ‖x-z‖ < r := by rwa [mem_ball,dist_eq_norm] at hx
    have hle := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd.le 2) hs.le).trans he
    rw [indicator_of_mem hx,radial,cutoff_one hc hle,mul_one]
    exact mul_le_mul_of_nonneg_right (h _ hx) (by positivity)
  · rw [indicator_of_notMem hx,radial]
    exact mul_nonneg (hp _) (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))

theorem Stationary.weighted_lower (h : Stationary σ T) {z : E}
    (hz : ∀ r, 0 < r → planeBall d r ≤ σ.real (ball z r))
    (hs : 0 < s) (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hM : 0 ≤ M) (hl : ∀ᵐ x ∂σ, -(M * w x) ≤ geoTangentLap T w x) :
    w z / 2 * (1/2)^d * (Real.pi^d / d.factorial) ≤
      Real.exp (M/(4*s)) * ∫ x, w x * radial d z (1/2) s x ∂σ := by
  have hc : (1:ℝ)/2 < 1 := by norm_num
  have hnear : ∀ᶠ x in 𝓝 z, w z / 2 ≤ w x := by
    rcases (hp z).eq_or_lt with he|he
    · rw [← he,zero_div]
      exact Eventually.of_forall hp
    · exact (hw.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self he))).mono
        fun _ h => le_of_lt h
  obtain ⟨r,hr,hr₁,hr₂⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
      ((show ∀ᶠ r in 𝓝[>] (0:ℝ), s*r^2 ≤ 1/2 from by
        have ht : Tendsto (fun r : ℝ => s*r^2) (𝓝[>] 0) (𝓝 0) := by
          simpa using (show Continuous (fun r : ℝ => s*r^2) by fun_prop).continuousWithinAt
            (x := 0) (s := Ioi 0) |>.tendsto
        exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => le_of_lt h).and
        (show ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ ball z r, w z / 2 ≤ w x from by
          obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hnear
          filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with a ha
          exact fun _ hx => hb (lt_trans hx ha)))).exists
  change 0 < r at hr
  let t := (1/2)/r^2
  have ht : 0 < t := by unfold t; positivity
  have hst : s ≤ t := (le_div_iff₀ (by positivity)).mpr hr₁
  have htr : t*r^2 = 1/2 := div_mul_cancel₀ _ (by positivity)
  have h₁ := (mul_le_mul_of_nonneg_left (hz r hr)
    (show 0 ≤ w z / 2 * t^d from mul_nonneg (div_nonneg (hp _) (by norm_num)) (by positivity))).trans
    (geo_weighted_small_ball z hw.continuous hp hr ht htr.le hr₂)
  have he : w z / 2 * t^d * planeBall d r = w z / 2 * (1/2)^d * (Real.pi^d / d.factorial) := by
    rw [planeBall,pow_mul,← htr]
    ring
  rw [he] at h₁
  refine h₁.trans ((le_mul_of_one_le_left ?_ (Real.one_le_exp (by positivity :
    0 ≤ M/(4*t)))).trans (h.weighted_antitone z hc hw hp hM hl hs ht hst))
  exact le_trans (by have := hp z; positivity) h₁

end
end Bogomolov