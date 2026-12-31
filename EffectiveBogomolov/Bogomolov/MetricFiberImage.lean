import Bogomolov.MetricSeriesLift

/-! Identification of all geometric cone points of a subvariety with
the scaled representatives in its complex fiber. -/

open Set Filter Module MeasureTheory MvPolynomial
namespace Bogomolov
noncomputable section

variable {X I A F : Type*} [Field F] {P : X → I → F} {R : A → I → ℂ}
    {τ : F →+* ℂ} {S : Set A}

/-- An arithmetic presentation and its geometric image in a specific
complex projective coordinate system. -/
structure MetricFiberImage (P : X → I → F) (τ : F →+* ℂ) (R : A → I → ℂ) (S : Set A) : Prop where
  point : ∀ x, ∃ a ∈ S, ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x = c • R a
  cone : ∀ a ∈ S, R a ∈ metricCone (fun x => τ ∘ P x)

theorem metricFiberImage_closure (f : X → A)
    (hf : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ R (f x) = a • (τ ∘ P x)) (hr : ∀ x, R x ≠ 0)
    (hS : S = @closure A (zariski R) (range f)) :
    MetricFiberImage P τ R S := by
  let _ := zariski R
  refine ⟨fun x => ?_,fun a ha => ⟨hr a,fun g hg => ?_⟩⟩
  · obtain ⟨c,hc,he⟩ := hf x
    exact ⟨f x,hS.symm ▸ subset_closure (mem_range_self x),c⁻¹,inv_ne_zero hc,
      by rw [he,inv_smul_smul₀ hc]⟩
  · have hl : locusIdeal R S = locusIdeal (fun x => τ ∘ P x) univ := by
      rw [hS,geo_locus_closure,← image_univ,geo_reparam_locus hf]
    refine locus_eval R (hl.symm ▸ ?_) ha
    exact Ideal.subset_span ⟨hg.1,fun x => hg.2 x.val⟩

theorem MetricFiberImage.cover (h : MetricFiberImage P τ R S)
    (hr : projectivelyClosed R) (hS : @IsClosed A (zariski R) S)
    {z : I → ℂ} (hz : z ∈ metricCone (fun x => τ ∘ P x)) :
    ∃ x ∈ S, ∃ c : ℂ, c ≠ 0 ∧ z = c • R x := by
  have HC := closed_locus hr hS
  obtain ⟨x,c,hc,he⟩ := HC z hz.1 (by
    rintro p ⟨⟨d,hd⟩,hp⟩
    apply hz.2 p
    refine ⟨⟨d,hd⟩,fun a => ?_⟩
    obtain ⟨y,hy,b,_,hb⟩ := h.point a
    change eval (τ ∘ P a) p = 0
    rw [hb,hd.eval_smul,show eval (R y) p = 0 from hp ⟨y,hy⟩,mul_zero])
  exact ⟨x.val,x.prop,c,hc,he⟩

variable [Fintype I] {Y : Type*} {l : Ultrafilter Y} (B : GeoExtension τ l)

theorem GeoExtension.metricFiberImage {P : A → I → F} [AddCommGroup A]
    (H : KummerPresentation P) (S : Set A) :
    MetricFiberImage (arith_slice P S) τ (B.coords H) (B.subvar H S) := by
  refine metricFiberImage_closure (B.embed H ∘ (Subtype.val : S → A))
    (fun x => B.coords_embed H x) (B.coords_ne H) ?_
  rw [GeoExtension.subvar,range_comp,Subtype.range_coe]

theorem SeriesChart.metricLift_independent_of_image {K : Type*} [Field K] {σ : K →+* F}
    {n : ℕ} (C : SeriesChart (seriesPower P n) σ) (h : MetricFiberImage P τ R S) :
    MetricSectionIndependent R S (C.metricLift τ) := by
  refine C.metricLift_independent τ fun x => ?_
  obtain ⟨y,hy,c,_,hc⟩ := h.point x
  exact ⟨y,hy,c,hc⟩

end
end Bogomolov
