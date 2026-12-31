import Bogomolov.GeoTanAffineBertini

/-! Independence of projective coordinate ratios obtained from an
independent tuple on the affine cone. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {F A L : Type*} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]

theorem geo_independent_of_generated {d : ℕ} {u v : Fin d → A}
    (hu : AlgebraicIndependent F u)
    (h : ∀ i, u i ∈ Algebra.adjoin F (range v)) : AlgebraicIndependent F v := by
  let f := aeval (R := F) v
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  let w : Fin d → f.range := fun i => ⟨u i,h i⟩
  have hw : AlgebraicIndependent F w := AlgebraicIndependent.of_comp f.range.val hu
  by_contra hn
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,hp'⟩ := hn
  obtain ⟨t,ht⟩ := geo_independent_lift f.rangeRestrict f.rangeRestrict_surjective p hp'
    (Subtype.ext hp) hw
  have hle := ht.lift_cardinalMk_le_trdeg.trans_eq
    (IsTranscendenceBasis.mvPolynomial (Fin d) F).lift_cardinalMk_eq_trdeg.symm
  simp at hle

theorem geo_ratios_independent {d : ℕ} {u : Fin (d+1) → L}
    (hu : AlgebraicIndependent F u) :
    AlgebraicIndependent F (fun i : Fin d => (u 0)⁻¹ * u i.succ) := by
  let v : Fin (d+1) → L := Fin.cons (u 0) (fun i => (u 0)⁻¹ * u i.succ)
  have hz : u 0 ≠ 0 := fun h => hu.transcendental 0 (h.symm ▸ isAlgebraic_zero)
  have hv (i) : v i ∈ Algebra.adjoin F (range v) := Algebra.subset_adjoin (mem_range_self i)
  have h₀ : u 0 ∈ Algebra.adjoin F (range v) := by simpa [v] using hv 0
  have hm : ∀ i, u i ∈ Algebra.adjoin F (range v) := by
    intro i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ j => simpa [v,← mul_assoc,hz] using mul_mem h₀ (hv j.succ)
  have ht := (geo_independent_of_generated hu hm).comp _ (Fin.succ_injective d)
  simpa [Function.comp_def,v] using ht

def geoRatio {I : Type*} (v : I → L) (i k : I) := (v i)⁻¹ * v k

abbrev GeoRatioRing {I : Type*} (F : Type*) [Field F] [Algebra F L]
    (v : I → L) (i : I) := (aeval (R := F) (geoRatio v i)).range

def geoRatioCoord {I : Type*} (F : Type*) [Field F] [Algebra F L]
    (v : I → L) (i k : I) : GeoRatioRing F v i :=
  ⟨geoRatio v i k,X k,aeval_X _ k⟩

theorem geoRatioCoord_self {I : Type*} {v : I → L} {i : I} (h : v i ≠ 0) :
    geoRatioCoord F v i i = 1 := Subtype.ext (inv_mul_cancel₀ h)

theorem geoRatioCoord_adjoin {I : Type*} (v : I → L) (i : I) :
    Algebra.adjoin F (range (geoRatioCoord F v i)) = ⊤ := by
  have he : aeval (R := F) (geoRatioCoord F v i) =
      (aeval (R := F) (geoRatio v i)).rangeRestrict := by
    ext k
    rw [aeval_X]
    change geoRatio v i k = aeval (R := F) (geoRatio v i) (X k)
    rw [aeval_X]
  rw [Algebra.adjoin_range_eq_range_aeval,he,AlgHom.range_eq_top]
  exact AlgHom.rangeRestrict_surjective _

theorem geoRatioCoord_independent {I : Type*} {v : I → L} {d : ℕ}
    {j : Fin (d+1) → I} (h : AlgebraicIndependent F (v ∘ j)) :
    AlgebraicIndependent F (fun k : Fin d => geoRatioCoord F v (j 0) (j k.succ)) :=
  by
    apply AlgebraicIndependent.of_comp (GeoRatioRing F v (j 0)).val
    change AlgebraicIndependent F (fun k : Fin d => (v (j 0))⁻¹ * v (j k.succ))
    exact geo_ratios_independent (d := d) (u := v ∘ j) h

end
end Bogomolov