import Bogomolov.GeoTanSignedDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Signed pushforwards with integral densities are stable under
measurable partition and under replacement of a weight on a null set.
A constant integer density on a nonempty open set is detected by
smooth tests supported in that set. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Metric
open scoped ContDiff
noncomputable section
variable {W ι X : Type*} [MeasurableSpace W] [TopologicalSpace W] [BorelSpace W]
    [MeasurableSpace X] {μ : Measure X} {ν : Measure W}
    {q : X → W} {w : X → ℝ}

def GeoSignedPush (μ : Measure X) (ν : Measure W) (w : X → ℝ) (q : X → W) :=
  GeoIntegerDensity ν (∫ x, ‖w x‖ ∂μ) (fun f => ∫ x, w x * f (q x) ∂μ)

omit [BorelSpace W] in
theorem GeoIntegerDensity.congr {C D : ℝ} {I J : (W → ℝ) → ℝ}
    (h : GeoIntegerDensity ν C I) (he : C = D)
    (h' : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → I f = J f) :
    GeoIntegerDensity ν D J := by
  obtain ⟨m,hi,hz,hb,hm⟩ := h
  exact ⟨m,hi,hz,hb.trans_eq he,fun f hf hc => (h' f hf hc).symm.trans (hm _ hf hc)⟩

omit [BorelSpace W] in
theorem GeoSignedPush.congr {w' : X → ℝ} (h : GeoSignedPush μ ν w q)
    (he : w =ᵐ[μ] w') : GeoSignedPush μ ν w' q :=
  GeoIntegerDensity.congr h
    (integral_congr_ae (he.mono fun _ h' => congrArg norm h'))
    (fun _ _ _ => integral_congr_ae (he.mono fun _ h' => congrArg (· * _) h'))

theorem GeoSignedPush.iUnion [Countable ι] {s : ι → Set X} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hi : IntegrableOn w (⋃ i, s i) μ) (hq : AEMeasurable q (μ.restrict (⋃ i, s i)))
    (h : ∀ i, GeoSignedPush (μ.restrict (s i)) ν w q) :
    GeoSignedPush (μ.restrict (⋃ i, s i)) ν w q := by
  have hb := hasSum_integral_iUnion hm hd hi.norm
  refine (GeoIntegerDensity.tsum h hb.summable).congr hb.tsum_eq (fun f hf hc => ?_)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
  exact (integral_iUnion hm hd (hi.mul_bdd
    (hf.measurable.comp_aemeasurable hq).aestronglyMeasurable (ae_of_all _ fun x => hB _))).symm

omit [BorelSpace W] in
theorem GeoSignedPush.of_regular {t : Set X}
    (h : GeoSignedPush (μ.restrict t) ν w q) (hz : ∀ᵐ x ∂μ, x ∉ t → w x = 0) :
    GeoSignedPush μ ν w q := by
  refine GeoIntegerDensity.congr h ?_ (fun f _ _ => ?_)
  · exact setIntegral_eq_integral_of_ae_compl_eq_zero
      (hz.mono fun _ h he => by rw [h he,norm_zero])
  · exact setIntegral_eq_integral_of_ae_compl_eq_zero
      (hz.mono fun _ h he => by rw [h he,zero_mul])

end
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem GeoIntegerDensity.constant {C a : ℝ} {I : (W → ℝ) → ℝ} {U : Set W}
    (h : GeoIntegerDensity volume C I) (ho : IsOpen U) (hne : U.Nonempty)
    (he : ∀ f : W → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
      I f = a * ∫ x, f x) : ∃ n : ℤ, (n:ℝ) = a := by
  obtain ⟨m,hi,hz,_,hm⟩ := h
  have hh : ∀ᵐ x ∂volume, x ∈ U → m x - a = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.locallyIntegrable.sub (locallyIntegrable_const a)).locallyIntegrableOn U) ?_
    intro g hg hc hs
    have h' := he g (hg.of_le (by simp)) hc hs
    rw [hm _ hg.continuous hc] at h'
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hg.continuous
    have hint := hi.mul_bdd hg.continuous.measurable.aestronglyMeasurable (ae_of_all _ hB)
    have hg' := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    simp only [smul_eq_mul,mul_comm (g _),sub_mul]
    rw [integral_sub hint (hg'.const_mul _),integral_const_mul,h',sub_self]
  by_contra hn
  apply (ho.measure_pos volume hne).ne'
  refine measure_mono_null ?_ (ae_iff.mp (hh.and hz))
  intro x hx h'
  obtain ⟨n,hn'⟩ := h'.2
  exact hn ⟨n,hn'.trans (sub_eq_zero.mp (h'.1 hx))⟩

end
end Bogomolov