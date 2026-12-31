import Bogomolov.LocalTest
import Bogomolov.Hessian

/-! The initial condition and long-time limit of anisotropic heat flow.
Invariance of the integral on a whole period cell kills every nonzero mode. -/
open MeasureTheory ProbabilityTheory Real Module Filter Topology Set
open scoped RealInnerProductSpace Pointwise ENNReal
namespace Bogomolov
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Γ : AddSubgroup E} {f g : E → ℝ} {D : Set E}

theorem cell_finite (hD : 0 < volume.real D) : IsFiniteMeasure (volume.restrict D) := by
  have hfin : volume D ≠ ∞ := by intro h; simp [Measure.real,h] at hD
  exact ⟨by simpa using hfin.lt_top⟩

theorem cell_add (hD : 0 < volume.real D) (hf : Trig Γ f) (hg : Trig Γ g) :
    cellAverage D (fun x => f x + g x) = cellAverage D f + cellAverage D g := by
  have := cell_finite hD
  have hi (p : E → ℝ) (h : Trig Γ p) : Integrable p (volume.restrict D) :=
    h.integrable_comp measurable_id
  rw [cellAverage,integral_add (hi f hf) (hi g hg),add_div]
  rfl

theorem cell_wave_zero [Countable Γ] (hD : IsAddFundamentalDomain Γ D volume)
    {k : E} (hk : Frequency Γ k) (hn : k ≠ 0) (a : ℝ) :
    cellAverage D (wave k a) = 0 := by
  let w := (π / ‖k‖^2) • k
  have hkw : ⟪k,w⟫ = π := by
    unfold w
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)]
  have hneg : (fun x => wave k a (w+x)) = fun x => -wave k a x := by
    funext x
    rw [wave,inner_add_right,hkw,add_assoc,add_comm,Real.cos_add_pi,wave]
  have h := hD.setIntegral_eq (hD.vadd_of_comm w)
    (f := wave k a) (fun u => (Trig.mode hk a).periodic u.property)
  have h' : (∫ x in D, wave k a x ∂volume) = ∫ x in D, wave k a (w+x) ∂volume :=
    h.trans ((measurePreserving_add_left volume w).setIntegral_image_emb
      (measurableEmbedding_addLeft w) (wave k a) D)
  rw [hneg,integral_neg] at h'
  exact div_eq_zero_iff.mpr (Or.inl (by linarith))

variable [MeasurableSpace X] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ρ : Measure X) [IsProbabilityMeasure ρ] (p : X → E)

def pathMean (q : ι → ℝ) (R : ℝ) (f : E → ℝ) (s : ℝ) :=
  ∫ x, evolve b q R s f (p x) ∂ρ

theorem pathMean_zero (hp : Measurable p) (q : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hf : Trig Γ f) : pathMean b ρ p q R f 0 = heatAverage ρ p R f := by
  unfold heatAverage pathMean
  rw [integral_prod _ (hf.integrable_comp (diffuse_measurable hp R))]
  simp_rw [evolve_zero b q hR]

theorem pathMean_add (hp : Measurable p) (q : ι → ℝ) (R : ℝ)
    (hf : Trig Γ f) (hg : Trig Γ g) :
    pathMean b ρ p q R (fun x => f x + g x) =
      fun s => pathMean b ρ p q R f s + pathMean b ρ p q R g s := by
  funext s
  unfold pathMean evolve
  rw [blur_add _ hf hg]
  exact integral_add ((hf.evolve b q R s).integrable_comp hp)
    ((hg.evolve b q R s).integrable_comp hp)

omit [IsProbabilityMeasure ρ] [BorelSpace E] in
theorem pathMean_scale (q : ι → ℝ) (R c : ℝ) (f : E → ℝ) :
    pathMean b ρ p q R (fun x => c*f x) =
      fun s => c*pathMean b ρ p q R f s := by
  funext s
  unfold pathMean evolve
  rw [blur_scale]
  exact integral_const_mul _ _

omit [IsProbabilityMeasure ρ] in
theorem pathMean_mode {q : ι → ℝ} (hq : ∀ i, 0 < q i) (R : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (k : E) (a : ℝ) :
    pathMean b ρ p q R (wave k a) s =
      exp (-(R^2*‖k‖^2+s*energy b q k)) * ∫ x, wave k a (p x) ∂ρ := by
  unfold pathMean
  rw [evolve_mode b hq R hs]
  exact integral_const_mul _ _

theorem pathMean_limit [Countable Γ] (hD : IsAddFundamentalDomain Γ D volume)
    (hv : 0 < volume.real D) (hp : Measurable p)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (R : ℝ) (hf : Trig Γ f) :
    Tendsto (pathMean b ρ p q R f) atTop (𝓝 (cellAverage D f)) := by
  induction hf with
  | @mode k hk a =>
    by_cases hn : k = 0
    · subst k
      have he : cellAverage D (wave (0:E) a) = cos a := by
        simp only [cellAverage,wave,inner_zero_left,zero_add,setIntegral_const,smul_eq_mul]
        field_simp
      rw [he]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      rw [pathMean_mode b ρ p hq R hs]
      simp [energy,wave]
    · rw [cell_wave_zero hD hk hn]
      have h := (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_mul_const (energy_pos b hq hn)
      have ha : Tendsto (fun s => R^2*‖k‖^2+s*energy b q k) atTop atTop :=
        tendsto_atTop_mono (fun s => le_add_of_nonneg_left (by positivity)) h
      have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha)).mul_const
        (∫ x, wave k a (p x) ∂ρ)
      rw [zero_mul] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      exact (pathMean_mode b ρ p hq R hs k a).symm
  | add hf hg ih ig =>
    rw [pathMean_add b ρ p hp q R hf hg,cell_add hv hf hg]
    exact ih.add ig
  | @scale c f hf ih =>
    have he : cellAverage D (fun x => c*f x) = c*cellAverage D f := by
      rw [cellAverage,integral_const_mul,cellAverage,mul_div_assoc]
    rw [pathMean_scale, he]
    exact ih.const_mul c

end
end Bogomolov
