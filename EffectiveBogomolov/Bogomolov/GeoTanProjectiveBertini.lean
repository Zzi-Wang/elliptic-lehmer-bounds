import Bogomolov.GeoTanPolarSeries

/-! Bertini for a sparse projective system in characteristic zero.
A single choice in arbitrary infinite coefficient sets meets any
prescribed nonempty open, gives a proper irreducible section, and
gives the ideal of the section up to graded saturation. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I ι F A : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Finite I] [Fintype ι] {P : A → I → F} {S : Set A}

set_option maxHeartbeats 900000 in
theorem geo_projective_bertini (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) S) (hs : @IsClosed _ (zariski P) S)
    (hd : 2 ≤ dimension P S)
    {s : ι → MvPolynomial I F} {d : ℕ} (h : ∀ i k, ∃ t, s t = X i * X k ^ d)
    (hh : ∀ t, (s t).IsHomogeneous (d+1))
    {G : (ι → F) → Prop} (hG : GeoGeneral G)
    (C : ι → Set F) (hC : ∀ t, (C t).Infinite) :
    ∃ c : ι → F, (∀ t, c t ∈ C t) ∧ G c ∧
      let f := geoCombination s c
      let T := {x ∈ S | eval (P x) f = 0}
      (∃ x ∈ S, eval (P x) f ≠ 0) ∧
      @IsClosed _ (zariski P) T ∧ @IsIrreducible _ (zariski P) T ∧
      GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T) := by
  let U := locusIdeal P S
  have _ : U.IsPrime := locus_prime hi
  let R := MvPolynomial I F ⧸ U
  let L := FractionRing R
  let φ := IsScalarTower.toAlgHom F R L
  have hφ : Function.Injective φ := IsFractionRing.injective R L
  obtain ⟨j,hj⟩ := geo_cone_basis hc hn hi hs
  let k : Fin (2+1) → I := j ∘ Fin.castLE (Nat.succ_le_succ hd)
  have hx : AlgebraicIndependent F (geoCoord U ∘ k) :=
    hj.1.comp _ (Fin.castLE_injective (Nat.succ_le_succ hd))
  have hx' : AlgebraicIndependent F ((φ ∘ geoCoord U) ∘ k) :=
    hx.map (f := φ) (Set.injOn_of_injective hφ)
  have h₀ : geoCoord U (k 0) ≠ 0 := fun e => hx.transcendental 0
    (by rw [Function.comp_apply,e]; exact isAlgebraic_zero)
  have h₁ : φ (geoCoord U (k 0)) ≠ 0 := fun e => h₀ (hφ (e.trans (map_zero φ).symm))
  let v := geoRatioCoord F (φ ∘ geoCoord U) (k 0)
  have hv : Algebra.adjoin F (range v) = ⊤ := geoRatioCoord_adjoin _ _
  have he : v (k 0) = 1 := geoRatioCoord_self (v := φ ∘ geoCoord U) h₁
  have hreg := geo_general_patch_all (F := F) h₀ (geoCoord U) (geo_polar_powers _ h)
  obtain ⟨c,hc',⟨hg,hcancel⟩,hpr⟩ := geo_bertini_polar hv he h
    (geoRatioCoord_independent (v := φ ∘ geoCoord U) (j := k) hx') (hG.and hreg) C hC
  refine ⟨c,hc',hg,geo_prime_chart_cut hc hn hs hv he ?_ (geo_form_combination hh c) hpr ?_⟩
  · rintro p ⟨⟨e,hp⟩,hz⟩
    have hm : p ∈ U := Ideal.subset_span ⟨⟨e,hp⟩,hz⟩
    have hz' := geo_normalized_eval (φ := φ) (v := geoCoord U) (i := k 0) h₁ hp
    rw [geoCoord_aeval,Ideal.Quotient.eq_zero_iff_mem.mpr hm,map_zero] at hz'
    exact Subtype.ext ((mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ h₁))
  · intro p e hp hdiv i
    obtain ⟨m,hm⟩ := geo_normalized_dvd (v := geoCoord U) (i := k 0) hφ h₁
      (geo_form_combination hh c) hp hdiv
    rw [geo_form_combination_eval] at hm
    obtain ⟨n,hn'⟩ := hcancel i _ m hm
    rw [← geo_form_combination_eval,geoCoord_aeval,geoCoord_aeval] at hn'
    refine ⟨n,geo_quotient_dvd_mem ?_⟩
    rw [map_mul,map_pow]
    exact hn'

end
end Bogomolov