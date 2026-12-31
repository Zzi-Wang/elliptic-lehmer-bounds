import Bogomolov.GeoTanGraphFlux

/-! A compactly supported divergence theorem on one regular chart
of the actual periodic lift. The test field need only have support
inside a smaller neighbourhood in the ambient space. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]

theorem geo_window_divergence {s K : Set W} (hs : IsOpen s) (hK : IsCompact K)
    (hk : K ⊆ s) {F : W → W} (hf : ∀ x ∈ s, ContDiffAt ℝ 1 F x)
    (hz : ∀ x ∈ s, x ∉ K → F x = 0) :
    ∫ x in s, geoDiv F x = 0 := by
  let G := s.indicator F
  have he (x) (hx : x ∈ s) : G =ᶠ[𝓝 x] F :=
    (hs.eventually_mem hx).mono fun _ h => Set.indicator_of_mem h _
  have h0 (x) (hx : x ∉ K) : G x = 0 := by
    by_cases hm : x ∈ s
    · exact (Set.indicator_of_mem hm _).trans (hz _ hm hx)
    · exact Set.indicator_of_notMem hm _
  have hv (x) (hx : x ∉ s) : G =ᶠ[𝓝 x] 0 :=
    (hK.isClosed.isOpen_compl.eventually_mem (show x ∈ Kᶜ from fun h => hx (hk h))).mono h0
  have hd : ContDiff ℝ 1 G := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ s
    · exact (hf _ hx).congr_of_eventuallyEq (he _ hx)
    · exact (show ContDiffAt ℝ 1 (0 : W → W) x from contDiffAt_const).congr_of_eventuallyEq
        (hv _ hx)
  have hi : geoDiv G = s.indicator (geoDiv F) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,geoDiv,(he x hx).fderiv_eq]
      rfl
    · rw [Set.indicator_of_notMem hx,geoDiv,(hv x hx).fderiv_eq,fderiv_zero]
      simp [geoTrace]
  rw [← integral_indicator hs.measurableSet,← hi]
  exact geo_div_integral hd (HasCompactSupport.intro hK h0)

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

def geoFirstVariation (S : Set A) (V : E → E) :=
  ∫ y, geoTangentialDiv D e S V y ∂geoCycleMeasure D e S

theorem geo_patch_stokes (hs : IntegralProper P S)
    {φ : W → E} {s K : Set W} (ho : IsOpen s) (hK : IsCompact K) (hk : K ⊆ s)
    (hd : finrank ℝ W = 2 * dimension P S) (hi : InjOn φ s)
    (hφ : ∀ x ∈ s, AnalyticAt ℝ φ x) (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ φ x))
    (hm : MapsTo φ s (geoPeriodicLift D e S)) {V : E → E} (hV : ContDiff ℝ 1 V)
    (hcov : ∀ y ∈ geoPeriodicLift D e S, y ∈ tsupport V → y ∈ φ '' K)
    (he : ∀ x ∈ s, geoDiv (geoFlux φ V) x = areaFactor φ x *
      geoTangentialDiv D e S V (φ x)) : geoFirstVariation D e S V = 0 := by
  have hc : ∀ᵐ y ∂geoCycleMeasure D e S, y ∉ φ '' s → geoTangentialDiv D e S V y = 0 := by
    filter_upwards [geoCycle_mem D e hs.closed] with y hy
    exact fun h => geoTangentialDiv_zero D e S (fun hv => h (image_mono hk (hcov _ hy hv)))
  have hμ : (geoCycleMeasure D e S).restrict (φ '' s) =
      (geoArea E (2 * dimension P S)).restrict (φ '' s) :=
    Measure.restrict_restrict_of_subset (mapsTo_iff_image_subset.mp hm)
  have ha := (geoTangentialDiv_aemeasurable D e hs hV).restrict (s := φ '' s)
  rw [hμ] at ha
  unfold geoFirstVariation
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hc,hμ,geo_area_integral hd ho.measurableSet
    (fun x hx => (hφ x hx).contDiffAt) hi hinj ha]
  refine (integral_congr_ae ?_).trans (geo_window_divergence ho hK hk
    (fun x hx => geoFlux_smooth (hφ x hx) (hinj x hx) hV.contDiffAt) ?_)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (he x hx).symm
  · intro x hx hne
    apply geoFlux_zero
    by_contra hn
    obtain ⟨y,hy,he⟩ := hcov _ (hm hx) (subset_tsupport _ hn)
    exact hne ((hi (hk hy) hx he) ▸ hy)

theorem geo_local_stokes (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {a : E} (ha : geoUniform D e a ∈ geoRegularOpen P S) :
    ∃ U ∈ 𝓝 a, ∀ V : E → E, ContDiff ℝ 1 V → tsupport V ⊆ U →
      geoFirstVariation D e S V = 0 := by
  let C := geoRegularChart D hs (geoRegularOpen_subset P S ha)
  let W := geoPlane D.toKummerPresentation e S (geoUniform D e a)
  let φ := C.graph D e a
  have _ := FiniteDimensional.proper_real W
  have hd : HasStrictFDerivAt φ W.subtypeₗᵢ.toContinuousLinearMap 0 :=
    C.graph_derivative D e a
  obtain ⟨ε,hε,hf⟩ := Metric.eventually_nhds_iff.mp (C.graph_flux D e he hs rfl ha)
  obtain ⟨δ,hδ,hl⟩ := geo_chart_metric hd (show (1:NNReal) < 2 by norm_num)
  let r := min ε δ
  let s := ball (0:W) r
  let K := closedBall (0:W) (r/2)
  have hr : 0 < r := lt_min hε hδ
  have hk : K ⊆ s := closedBall_subset_ball (half_lt_self hr)
  have hi : InjOn φ s := by
    have ht : s ⊆ ball 0 δ := ball_subset_ball (min_le_right _ _)
    intro x hx y hy h
    have hh := (hl x (ht hx) y (ht hy)).2
    rw [h,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  let U := {y | y ∈ geoPeriodicLift D e S → y ∈ φ '' K}
  have hU : U ∈ 𝓝 a := C.graph_covers D e rfl (closedBall_mem_nhds _ (half_pos hr))
  refine ⟨U,hU,fun V hv hs' => ?_⟩
  have ht (x) (hx : x ∈ s) : dist x 0 < ε := lt_of_lt_of_le hx (min_le_left _ _)
  exact geo_patch_stokes D e hs (φ := φ) isOpen_ball (isCompact_closedBall _ _) hk
    (geoPlane_rank _ e (geoRegularOpen_subset P S ha)) hi
    (fun x hx => (hf (ht x hx)).1) (fun x hx => (hf (ht x hx)).2.1)
    (fun x hx => (hf (ht x hx)).2.2.1) hv (fun _ hy hz => hs' hz hy)
    (fun x hx => (hf (ht x hx)).2.2.2 V hv)

end
end Bogomolov