import Bogomolov.GeoTanTopology

/-! Positive definiteness of the mean operator for the translated
tangents of a transverse complex subvariety. This applies to every
full-support sample of its regular locus, with merely measurable frames.
No regularity of the individual frame vectors is needed. -/
namespace Bogomolov
open Set Module MvPolynomial MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {I A E X ι κ : Type*} [Fintype I] [AddCommGroup A]
    {P : A → I → ℂ} {S : Set A} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    [TopologicalSpace X] [MeasurableSpace X]

theorem geoPlane_ae (hs : IntegralProper P S) (ht : transverse P S)
    {p : X → A} (hc : @Continuous X A _ (geoTopology D.toKummerPresentation) p)
    (hd : S ⊆ @closure _ (zariski P) (range p))
    {μ : Measure X} [μ.IsOpenPosMeasure] {W : Submodule ℝ E}
    (hw : ∀ᵐ x ∂μ, p x ∈ S ∧ (p x ∈ geoRegular P S →
      geoPlane D.toKummerPresentation e S (p x) ≤ W)) : W = ⊤ := by
  let _ := zariski P
  by_contra hn
  obtain ⟨_,f,hf,⟨a,ha,hne⟩,he⟩ := geoPlane_avoids D e hs ht hn
  obtain ⟨_,hval,x,rfl⟩ := mem_closure_iff.mp (hd ha) _ (basic_open P hf) hne
  let _ := geoTopology D.toKummerPresentation
  have hu : IsOpen {x | eval (P (p x)) f ≠ 0} :=
    (geo_basic_open D.toKummerPresentation hf).preimage hc
  apply (hu.measure_pos μ ⟨x,hval⟩).ne'
  refine measure_mono_null ?_ (ae_iff.mp hw)
  intro y hy hy'
  have h := he _ hy'.1 hy
  exact h.2 (hy'.2 h.1)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) [M.ρ.IsOpenPosMeasure]

theorem TorusSample.geo_mean_positive (hs : IntegralProper P S) (ht : transverse P S)
    {p : X → A} (hc : @Continuous X A _ (geoTopology D.toKummerPresentation) p)
    (hd : S ⊆ @closure _ (zariski P) (range p))
    (hT : ∀ᵐ x ∂M.ρ, p x ∈ S ∧ (p x ∈ geoRegular P S →
      geoPlane D.toKummerPresentation e S (p x) ≤ Submodule.span ℝ (range (M.T x))))
    {u : E} (hu : u ≠ 0) : 0 < ⟪u,M.mean u⟫ := by
  apply lt_of_le_of_ne (M.mean_range u).1
  intro he
  let W := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hw : ∀ᵐ x ∂M.ρ, p x ∈ S ∧ (p x ∈ geoRegular P S →
      geoPlane D.toKummerPresentation e S (p x) ≤ W) := by
    filter_upwards [hT,(M.mean_zero_iff u).mp he.symm] with x hx hz
    refine ⟨hx.1,fun ha => (hx.2 ha).trans ?_⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact LinearMap.mem_ker.mpr (hz k)
  have he' := geoPlane_ae D e hs ht hc hd hw
  have hme : u ∈ W := by rw [he']; trivial
  exact hu (inner_self_eq_zero.mp (show ⟪u,u⟫ = 0 from LinearMap.mem_ker.mp hme))

theorem TorusSample.geo_mean_kernel (hs : IntegralProper P S) (ht : transverse P S)
    {p : X → A} (hc : @Continuous X A _ (geoTopology D.toKummerPresentation) p)
    (hd : S ⊆ @closure _ (zariski P) (range p))
    (hT : ∀ᵐ x ∂M.ρ, p x ∈ S ∧ (p x ∈ geoRegular P S →
      geoPlane D.toKummerPresentation e S (p x) ≤ Submodule.span ℝ (range (M.T x))))
    (u : E) (hu : M.mean u = 0) : u = 0 := by
  by_contra hn
  exact (M.geo_mean_positive D e hs ht hc hd hT hn).ne (by rw [hu,inner_zero_right])

end
end Bogomolov
