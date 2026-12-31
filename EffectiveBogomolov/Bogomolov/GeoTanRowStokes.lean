import Bogomolov.GeoTanPiolaDerivative

/-! The integral of the Jacobian with one exact row vanishes on a
chart whenever the scalar primitive has compact support in the chart. -/
namespace Bogomolov
open Set Filter Topology Module Matrix MeasureTheory Equiv
noncomputable section
variable {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {s K : Set W} {f : W → ℝ}

theorem geo_window_partial (hs : IsOpen s) (hK : IsCompact K)
    (hk : K ⊆ s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hz : ∀ x ∈ s, x ∉ K → f x = 0)
    (v : W) : IntegrableOn (fun x => fderiv ℝ f x v) s ∧
      ∫ x in s, fderiv ℝ f x v = 0 := by
  let G := s.indicator f
  have he (x) (hx : x ∈ s) : G =ᶠ[𝓝 x] f :=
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
    · exact (show ContDiffAt ℝ 1 (0 : W → ℝ) x from contDiffAt_const).congr_of_eventuallyEq
        (hv _ hx)
  have hi : (fun x => fderiv ℝ G x v) = s.indicator (fun x => fderiv ℝ f x v) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,(he x hx).fderiv_eq]
    · rw [Set.indicator_of_notMem hx,(hv x hx).fderiv_eq,fderiv_zero]
      rfl
  have hc : HasCompactSupport G := HasCompactSupport.intro hK h0
  have hi' := ((hd.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := v))).integrable_of_hasCompactSupport (μ := volume)
    ((hc.fderiv ℝ).comp_left (g := fun L : W →L[ℝ] ℝ => L v) rfl)
  rw [← integrable_indicator_iff hs.measurableSet,← integral_indicator hs.measurableSet,← hi]
  refine ⟨hi',?_⟩
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ : W => (1:ℝ)) (g := G) (v := v)
    (by simp) (by simpa only [one_smul] using hi')
    (by simpa only [one_smul] using hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable one_ne_zero x)
  simpa using h

variable [Fintype ι] [DecidableEq ι]

theorem geo_row_window (b : ι → W) (i : ι) {G : ι → W → ℝ} (hs : IsOpen s)
    (hK : IsCompact K) (hk : K ⊆ s) (hG : ∀ x ∈ s, ∀ j, AnalyticAt ℝ (G j) x)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hz : ∀ x ∈ s, x ∉ K → f x = 0) :
    ∫ x in s, ((geoDMatrix b G x).updateRow i (fderiv ℝ f x ∘ b)).det = 0 := by
  let H := fun (σ : Perm ι) x => fderiv ℝ (geoPiola b i G f σ) x (b (σ i))
  have h (σ) : IntegrableOn (H σ) s ∧ ∫ x in s, H σ x = 0 := by
    exact geo_window_partial hs hK hk
      (fun x hx => geoPiola_smooth b i (hG x hx) (hf x hx) σ)
      (fun x hx hne => by rw [geoPiola,hz x hx hne,zero_mul,mul_zero]) _
  refine (setIntegral_congr_fun hs.measurableSet
    (g := fun x => ∑ σ, H σ x) (fun x hx =>
      (geoPiola_identity b i (hG _ hx) ((hf _ hx).differentiableAt one_ne_zero)).symm)).trans ?_
  rw [integral_finsetSum _ (fun σ _ => (h σ).1)]
  exact Finset.sum_eq_zero fun σ _ => (h σ).2

end
end Bogomolov