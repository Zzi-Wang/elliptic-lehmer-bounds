import Bogomolov.ProductRegular

/-! Transport of a fundamental domain under a linear uniformization
of the square. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section


theorem fundamental_of_bij {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    [MeasurableSpace F] (q : F →+ G) {B : Set F} (hm : MeasurableSet B)
    (hb : BijOn q B univ) (μ : Measure F) :
    IsAddFundamentalDomain q.ker B μ := by
  apply IsAddFundamentalDomain.mk' hm.nullMeasurableSet
  intro x
  obtain ⟨y,hy,he⟩ := hb.surjOn (mem_univ (q x))
  let g : q.ker := ⟨y-x,by rw [AddMonoidHom.mem_ker,map_sub,he,sub_self]⟩
  have hg : g.val + x = y := sub_add_cancel _ _
  refine ⟨g,show g.val + x ∈ B by rw [hg]; exact hy,?_⟩
  intro t ht
  apply Subtype.ext
  suffices t.val + x = g.val + x from add_right_cancel this
  rw [hg]
  change t.val + x ∈ B at ht
  exact hb.injOn ht hy (by rw [map_add,show q t.val = 0 from t.prop,zero_add,he])

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

    (L : planePair E ≃L[ℝ] F) (q : F →+ A × A)
    (hL : ∀ z, q (L z) = (geoUniform H e z.ofLp.1,geoUniform H e z.ofLp.2))

omit [FiniteDimensional ℝ F] in
include hL in
theorem pairCell_domain (μ : Measure F) :
    IsAddFundamentalDomain q.ker (L '' pairSet (geoCell H e) (geoCell H e)) μ := by
  apply fundamental_of_bij
  · exact L.toHomeomorph.measurableEmbedding.measurableSet_image'
      (pairSet_measurable (geoCell_measurable H e) (geoCell_measurable H e))
  have hb := geoCell_bijOn H e univ
  change BijOn (geoUniform H e) (geoCell H e ∩ (geoUniform H e ⁻¹' univ)) univ at hb
  rw [preimage_univ,inter_univ] at hb
  refine ⟨mapsTo_univ _ _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [hL,hL] at h
    exact congrArg L ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).injective
      (Prod.ext (hb.injOn hx.1 hy.1 (congrArg Prod.fst h))
        (hb.injOn hx.2 hy.2 (congrArg Prod.snd h))))
  · intro a _
    obtain ⟨x,hx,hx'⟩ := hb.surjOn (mem_univ a.1)
    obtain ⟨y,hy,hy'⟩ := hb.surjOn (mem_univ a.2)
    refine ⟨_,⟨WithLp.toLp 2 (x,y),⟨hx,hy⟩,rfl⟩,?_⟩
    rw [hL]
    exact Prod.ext hx' hy'

end
end Bogomolov
