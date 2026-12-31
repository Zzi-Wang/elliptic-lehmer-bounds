import Bogomolov.BallMonotonicity
import Mathlib.MeasureTheory.Measure.WithDensity

/-! At an embedded regular point use orthogonal graph coordinates and the
local area element. Control of the graph derivative at the origin suffices. -/
open Filter Topology MeasureTheory Set Metric Module
open scoped ENNReal RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace W] [BorelSpace W] [Nontrivial W] in
theorem asymptotic_isometry {φ : W → E} {L : W →ₗᵢ[ℝ] E}
    (hd : HasFDerivAt φ L.toContinuousLinearMap 0) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ u in 𝓝 0, ‖φ u - φ 0‖ ≤ c*‖u‖ := by
  filter_upwards [hd.isLittleO.def (sub_pos.mpr hc)] with u hu
  simp only [sub_zero,LinearIsometry.coe_toContinuousLinearMap] at hu
  calc
    _ ≤ ‖φ u - φ 0 - L u‖ + ‖L u‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [L.norm_map]; linarith

theorem density_chart_bounds (dim : finrank ℝ W = 2*d) {φ : W → E} {L : W →ₗᵢ[ℝ] E}
    (hd : HasFDerivAt φ L.toContinuousLinearMap 0) (hφ : Measurable φ) (hp : ∀ u, ‖u‖ ≤ ‖φ u - φ 0‖)
    {J : W → ℝ} (hJ : ContinuousAt J 0) (h1 : J 0 = 1)
    (hm : ∀ᶠ r in 𝓝[>] (0:ℝ), σ (ball (φ 0) r) =
      ∫⁻ u in φ ⁻¹' ball (φ 0) r, ENNReal.ofReal (J u) ∂volume)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (Real.pi^d / d.factorial) / c^(2*d+1) ≤ σ.real (ball (φ 0) r) / r^(2*d) ∧
      σ.real (ball (φ 0) r) / r^(2*d) ≤ (Real.pi^d / d.factorial)*c := by
  have hc' : 0 < c := by linarith
  have hj : ∀ᶠ u in 𝓝 0, 1/c < J u ∧ J u < c :=
    hJ.eventually (Ioo_mem_nhds (by rw [h1,div_lt_one hc']; exact hc) (by rwa [h1]))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp ((asymptotic_isometry hd hc).and hj)
  filter_upwards [hm,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
    with r hr hr' hrε
  change 0 < r at hr'
  change r < ε at hrε
  let U := φ ⁻¹' ball (φ 0) r
  have small : ball 0 (r/c) ⊆ U := by
    intro u hu
    have hu' : ‖u‖ < r/c := by simpa [mem_ball] using hu
    have hlt : dist u 0 < ε := (mem_ball.mp hu).trans_le ((div_le_self hr'.le hc.le).trans hrε.le)
    change dist (φ u) (φ 0) < r
    rw [dist_eq_norm]
    exact (hb hlt).1.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hc').mp hu')
  have large : U ⊆ ball 0 r := by
    intro u hu
    change dist (φ u) (φ 0) < r at hu
    rw [dist_eq_norm] at hu
    simpa [mem_ball] using (hp u).trans_lt hu
  have bounds (u : W) (hu : u ∈ U) : 1/c < J u ∧ J u < c :=
    (hb ((mem_ball.mp (large hu)).trans hrε)).2
  have lo : ENNReal.ofReal (1/c) * volume (ball (0:W) (r/c)) ≤ σ (ball (φ 0) r) := by
    rw [hr,← setLIntegral_const]
    apply le_trans _ (lintegral_mono_set (μ := volume)
      (f := fun u => ENNReal.ofReal (J u)) small)
    exact setLIntegral_mono' measurableSet_ball fun u hu =>
      ENNReal.ofReal_le_ofReal (bounds u (small hu)).1.le
  have hi : σ (ball (φ 0) r) ≤ ENNReal.ofReal c * volume (ball (0:W) r) := by
    rw [hr,← setLIntegral_const]
    refine le_trans ?_ (lintegral_mono_set (μ := volume) (f := fun _ => ENNReal.ofReal c) large)
    apply setLIntegral_mono'
    · exact hφ measurableSet_ball
    · exact fun u hu => ENNReal.ofReal_le_ofReal (bounds u hu).2.le
  rw [InnerProductSpace.volume_ball_of_dim_even dim,dim] at lo hi
  have l := ENNReal.toReal_mono measure_ball_ne_top lo
  have h := ENNReal.toReal_mono (by finiteness) hi
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/c), ENNReal.toReal_ofReal hc'.le,
    ENNReal.toReal_ofReal hr'.le,ENNReal.toReal_ofReal (by positivity : 0 ≤ r/c),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^d / d.factorial)] at l h
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),Measure.real]
  exact ⟨le_trans (le_of_eq (by rw [pow_succ,div_pow];field_simp)) l,
    h.trans (le_of_eq (by ring))⟩


theorem density_of_chart (dim : finrank ℝ W = 2*d) {φ : W → E} {L : W →ₗᵢ[ℝ] E}
    (hd : HasFDerivAt φ L.toContinuousLinearMap 0) (hφ : Measurable φ)
    (hp : ∀ u, ‖u‖ ≤ ‖φ u - φ 0‖)
    {J : W → ℝ} (hJ : ContinuousAt J 0) (h1 : J 0 = 1)
    (hm : ∀ᶠ r in 𝓝[>] (0:ℝ), σ (ball (φ 0) r) =
      ∫⁻ u in φ ⁻¹' ball (φ 0) r, ENNReal.ofReal (J u) ∂volume) :
    RegularDensity σ d (φ 0) := by
  let B := Real.pi^d / d.factorial
  have hl : Tendsto (fun c : ℝ => B / c^(2*d+1)) (𝓝[>] 1) (𝓝 B) := by
    have h : ContinuousAt (fun c : ℝ => B / c^(2*d+1)) 1 := by fun_prop (disch := positivity)
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi 1)
  have hu : Tendsto (fun c : ℝ => B*c) (𝓝[>] 1) (𝓝 B) := by
    have h : ContinuousAt (fun c : ℝ => B*c) 1 := by fun_prop (disch := positivity)
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi 1)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1)).and
      (hl.eventually (Ioi_mem_nhds hb))).exists
    exact (density_chart_bounds dim hd hφ hp hJ h1 hm (show 1 < c from hc)).mono
      fun _ h => lt_of_lt_of_le hc' h.1
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (1:ℝ)) (a := 1)).and
      (hu.eventually (Iio_mem_nhds hb))).exists
    exact (density_chart_bounds dim hd hφ hp hJ h1 hm (show 1 < c from hc)).mono
      fun _ h => lt_of_le_of_lt h.2 hc'

end
end Bogomolov
