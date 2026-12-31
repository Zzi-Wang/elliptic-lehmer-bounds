import Bogomolov.GeoTanAmbient

/-! Lifting algebraically independent functions along a strict closed
immersion adds at least one independent function. Together with the
Hilbert flag this determines the transcendence degree of the cone. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I A R B F : Type*} [Field F] {n : ℕ}

theorem geo_independent_lift [CommRing R] [IsDomain R] [CommRing B]
    [Algebra F R] [Algebra F B] (φ : R →ₐ[F] B) (hs : Function.Surjective φ)
    (a : R) (ha : a ≠ 0) (he : φ a = 0)
    {v : Fin n → B} (hv : AlgebraicIndependent F v) :
    ∃ w : Fin (n+1) → R, AlgebraicIndependent F w := by
  choose u hu using fun i => hs (v i)
  have hφ : AlgebraicIndependent F (φ ∘ u) := by
    rw [show φ ∘ u = v from funext hu]
    exact hv
  have ht : Transcendental (Algebra.adjoin F (range u)) a := by
    intro h
    obtain ⟨t,_,r,hr,hr'⟩ := h.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ha)
    have hmem : r.val ∈ (aeval (R := F) u).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact r.prop
    obtain ⟨f,hf⟩ := hmem
    change aeval u f = r.val at hf
    have hz : φ r.val = 0 := by
      change φ (algebraMap (Algebra.adjoin F (range u)) R r) = 0
      rw [← hr',map_mul,he,zero_mul]
    have hf' := hφ.eq_zero_of_aeval_eq_zero f (by
      rw [← hf,comp_aeval_apply] at hz
      exact hz)
    apply hr
    apply Subtype.ext
    rw [← hf,hf',map_zero]
    rfl
  have hi := ((AlgebraicIndependent.of_comp φ hφ).option_iff_transcendental a).mpr ht
  let e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_,hi.comp e.symm e.symm.injective⟩

theorem geoCoord_adjoin (U : Ideal (MvPolynomial I F)) :
    Algebra.adjoin F (range (geoCoord U)) = ⊤ := by
  have h : aeval (geoCoord U) = Ideal.Quotient.mkₐ F U := by
    ext i
    simp [geoCoord]
  rw [Algebra.adjoin_range_eq_range_aeval,h,AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective _ _

theorem geoCoord_basis [Finite I] {U : Ideal (MvPolynomial I F)} (hu : U.IsPrime) :
    ∃ m : ℕ, ∃ j : Fin m → I, IsTranscendenceBasis F (geoCoord U ∘ j) := by
  classical
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (range (geoCoord U)))
      (MvPolynomial I F ⧸ U) := by
    exact ⟨fun a => isAlgebraic_algebraMap (A := MvPolynomial I F ⧸ U)
      (⟨a,by rw [geoCoord_adjoin]; trivial⟩ : Algebra.adjoin F (range (geoCoord U)))⟩
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_subset (R := F) (range (geoCoord U))
  have hfin : t.Finite := (finite_range _).subset ht
  let _ := hfin.fintype
  choose j hj using fun x : t => ht x.prop
  have he : geoCoord U ∘ j = (Subtype.val : t → MvPolynomial I F ⧸ U) := funext hj
  refine ⟨Fintype.card t,j ∘ (Fintype.equivFin t).symm,?_⟩
  rw [← Function.comp_assoc,he]
  exact IsTranscendenceBasis.comp_equiv _ hb

variable {P : A → I → F} {S : Set A}

theorem geo_cone_zero (hs : S.Nonempty) :
    ∀ f ∈ locusIdeal P S, aeval (R := F) (0 : I → F) f = 0 := by
  obtain ⟨x,hx⟩ := hs
  suffices locusIdeal P S ≤ RingHom.ker (eval (0 : I → F)) from
    fun _ hf => by rw [aeval_eq_eval]; exact this hf
  apply Ideal.span_le.mpr
  rintro f ⟨⟨d,hd⟩,he⟩
  have h := hd.eval_smul 0 (P x)
  rw [zero_smul,he ⟨x,hx⟩,mul_zero] at h
  exact h

theorem geo_cone_independent [Finite I] [IsAlgClosed F] (hc : projectivelyClosed P)
    (hn : ∀ x, P x ≠ 0) (hs : @IsIrreducible _ (zariski P) S)
    (hS : @IsClosed _ (zariski P) S) (hk : n ≤ dimension P S) :
    ∃ w : Fin (n+1) → MvPolynomial I F ⧸ locusIdeal P S, AlgebraicIndependent F w := by
  have hu := locus_prime hs
  induction n generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := hs.1
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
    let φ := Ideal.Quotient.liftₐ (locusIdeal P S) (aeval (0 : I → F)) (geo_cone_zero hs.1)
    have hφ : Function.Surjective φ := fun a => ⟨algebraMap F _ a,φ.commutes a⟩
    have hne : geoCoord (locusIdeal P S) i ≠ 0 := by
      intro h
      have he := locus_eval P (Ideal.Quotient.eq_zero_iff_mem.mp h) hx
      rw [eval_X] at he
      exact hi he
    have hz : φ (geoCoord (locusIdeal P S) i) = 0 := by
      change aeval (0 : I → F) (X i : MvPolynomial I F) = 0
      rw [aeval_X]
      rfl
    exact geo_independent_lift φ hφ _ hne hz (v := (0 : Fin 0 → F)) algebraicIndependent_empty_type
  | succ n ih =>
    obtain ⟨Z,hZ,hc',hs',hd⟩ := hyperplane_step hc hn hs hS hk
    obtain ⟨w,hw⟩ := ih hs' hc' hd (locus_prime hs')
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset hZ
    obtain ⟨_,f,_,hf,hne⟩ := separate_form P hc' hx'
    let φ := Ideal.Quotient.factorₐ F (locus_antitone P hZ.1)
    have hn' : Ideal.Quotient.mk (locusIdeal P S) f ≠ 0 :=
      fun h => hne (locus_eval P (Ideal.Quotient.eq_zero_iff_mem.mp h) hx)
    exact geo_independent_lift φ (Ideal.Quotient.factor_surjective (locus_antitone P hZ.1)) _ hn'
      (Ideal.Quotient.eq_zero_iff_mem.mpr hf) hw

theorem geo_cone_basis [Finite I] [IsAlgClosed F] (hc : projectivelyClosed P)
    (hn : ∀ x, P x ≠ 0) (hs : @IsIrreducible _ (zariski P) S)
    (hS : @IsClosed _ (zariski P) S) :
    ∃ j : Fin (dimension P S + 1) → I, IsTranscendenceBasis F (geoCoord (locusIdeal P S) ∘ j) := by
  have hu := locus_prime hs
  obtain ⟨m,j,hj⟩ := geoCoord_basis hu
  obtain ⟨v,hv⟩ := geo_cone_independent hc hn hs hS le_rfl
  have hle := hv.lift_cardinalMk_le_trdeg.trans_eq hj.lift_cardinalMk_eq_trdeg.symm
  have h₁ : dimension P S + 1 ≤ m := by simpa using hle
  have h₂ : m ≤ dimension P S + 1 := by simpa using geoCoord_card_le hj.1
  obtain rfl := h₂.antisymm h₁
  exact ⟨j,hj⟩

end
end Bogomolov
