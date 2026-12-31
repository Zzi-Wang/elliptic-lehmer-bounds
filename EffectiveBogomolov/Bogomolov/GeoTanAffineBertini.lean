import Bogomolov.GeoTanGeneralShift

/-! Affine Bertini with prescribed infinite sets of coefficients.
The tuple need not be a basis. It suffices that the functions
generate the algebra and one of them is the constant one. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι F A : Type*} [Field F] [CommRing A] [IsDomain A] [Algebra F A] [Fintype ι]
    {v : ι → A}

theorem geo_generator_basis (hv : Algebra.adjoin F (range v) = ⊤)
    {w : Fin 2 → A} (hw : AlgebraicIndependent F w) :
    ∃ (d : ℕ) (j : Fin d → ι), 2 ≤ d ∧ IsTranscendenceBasis F (v ∘ j) := by
  classical
  have _ : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) A := by
    exact ⟨fun a => isAlgebraic_algebraMap (A := A)
      (⟨a,by rw [hv]; trivial⟩ : Algebra.adjoin F (range v))⟩
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_subset (R := F) (range v)
  have hfin : t.Finite := (finite_range _).subset ht
  let _ := hfin.fintype
  choose j hj using fun x : t => ht x.prop
  let e := (Fintype.equivFin t).symm
  have h : IsTranscendenceBasis F (v ∘ j ∘ e) := by
    rw [← Function.comp_assoc,show v ∘ j = (Subtype.val : t → A) from funext hj]
    exact IsTranscendenceBasis.comp_equiv _ hb
  have hle := hw.lift_cardinalMk_le_trdeg.trans_eq h.lift_cardinalMk_eq_trdeg.symm
  exact ⟨_,j ∘ e,by simpa using hle,h⟩

omit [Fintype ι] [IsDomain A] in
theorem geo_basis_with_constant {i : ι} {d : ℕ} {j : Fin d → ι}
    (hi : v i = 1) (hx : AlgebraicIndependent F (v ∘ j)) :
    Function.Injective (geoTuple i j) ∧ v ∘ geoTuple i j = geoTuple 1 (v ∘ j) := by
  have h (k) : i ≠ j k := by
    intro he
    have hv : (v ∘ j) k = 1 := (congrArg v he.symm).trans hi
    exact hx.transcendental k (hv.symm ▸ isAlgebraic_one)
  refine ⟨?_,?_⟩
  · rintro (a|a) (b|b) hab
    · rfl
    · exact (h b hab).elim
    · exact (h a hab.symm).elim
    · exact congrArg some (hx.injective (congrArg v hab))
  · funext a
    cases a <;> simp [geoTuple,hi]

theorem geo_affine_bertini [CharZero F] [IsAlgClosed F]
    (hv : Algebra.adjoin F (range v) = ⊤) {i : ι} (hi : v i = 1)
    {w : Fin 2 → A} (hw : AlgebraicIndependent F w)
    {P : (ι → F) → Prop} (hP : GeoGeneral P)
    (S : ι → Set F) (hs : ∀ k, (S k).Infinite) :
    ∃ c : ι → F, (∀ k, c k ∈ S k) ∧ P c ∧ Prime (geoCombination v c) := by
  classical
  have hfs : Function.Surjective (aeval (R := F) v) := by
    rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at hv
    exact hv
  have _ := Algebra.FiniteType.of_surjective _ hfs
  have _ := Algebra.FiniteType.isNoetherianRing F A
  obtain ⟨d,j,hd,hx⟩ := geo_generator_basis hv hw
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨hj,he⟩ := geo_basis_with_constant hi hx.1
  obtain ⟨p,hp,hp'⟩ := hP
  obtain ⟨a,ha,hpa,hz⟩ := ((geo_general_basic hp).and (geo_general_birational hv hx)).exists S hs
  have h := geo_prime_directions hx hz hv
  rw [← he] at h
  obtain ⟨c,hc,hpc,hprime⟩ := geoAdjust_exists a (geoTuple i j) hs ha hj hpa v h
  exact ⟨_,hc,hp' _ hpc,hprime⟩

end
end Bogomolov