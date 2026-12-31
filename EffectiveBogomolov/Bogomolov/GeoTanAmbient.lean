import Bogomolov.GeoTanKernel
import Bogomolov.HilbertChain
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! A coordinate transcendence basis on the cone has at most one
more element than the Hilbert dimension of its projectivization.
The estimate uses coordinate flags and projection of evaluation tensors. -/
namespace Bogomolov
open MvPolynomial Set Module
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I J A F : Type*} [Field F]

def geoVars (F : Type*) [Field F] (s : Finset J) : Ideal (MvPolynomial J F) :=
  Ideal.span (X '' (s : Set J)ᶜ)

theorem geoVars_hom (F : Type*) [Field F] (s : Finset J) :
    (geoVars F s).IsHomogeneous (homogeneousSubmodule J F) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i,_,rfl⟩
  exact ⟨1,isHomogeneous_X F i⟩

theorem geoVars_not_mem (F : Type*) [Field F] {s : Finset J} {i : J} (hi : i ∈ s)
    (n : ℕ) : (X i)^n ∉ geoVars F s := by
  classical
  rw [geoVars,span_X_image_eq_ker_aeval_ite_mem,RingHom.mem_ker]
  change aeval _ (X i ^ n : MvPolynomial J F) ≠ 0
  simp only [map_pow,aeval_X,compl_compl,Finset.mem_coe,ite_eq_left hi]
  exact pow_ne_zero _ (X_ne_zero i)

theorem geoVars_pos [Finite J] (F : Type*) [Field F] {s : Finset J} (hs : s.Nonempty)
    (n : ℕ) : 0 < hilbert (geoVars F s) n := by
  obtain ⟨i,hi⟩ := hs
  have h := (isHomogeneous_X F i).pow n
  rw [one_mul] at h
  exact hilbert_pos_of_form h (geoVars_not_mem F hi _)

theorem geoVars_dim [Finite J] (F : Type*) [Field F] (s : Finset J) :
    s.card ≤ dimOf (hilbert (geoVars F s)) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hle : geoVars F (insert a s) ≤ geoVars F s :=
        Ideal.span_mono (image_mono (compl_subset_compl.mpr (Finset.coe_subset.mpr
          (Finset.subset_insert _ _))))
      have hprim : (geoVars F (insert a s)).IsPrime := span_X_image_isPrime _
      have hn : X a ∉ geoVars F (insert a s) := by
        simpa only [pow_one] using geoVars_not_mem F (Finset.mem_insert_self a s) 1
      have hc : (geoVars F (insert a s)).colon {X a} = geoVars F (insert a s) := by
        apply le_antisymm
        · intro f hf
          exact (hprim.mem_or_mem (Submodule.mem_colon_singleton.mp hf)).resolve_right hn
        · exact fun _ hf => Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hf)
      have hlt := hilbert_dim_lt (geoVars_hom F _) (geoVars_hom F _) hle
        (geoVars_pos F hs) (isHomogeneous_X F a) (X_ne_zero _)
        (Ideal.subset_span (mem_image_of_mem X (show a ∈ (s : Set J)ᶜ from ha))) hc
      rw [Finset.card_insert_of_notMem ha]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem geo_full_dim [Fintype J] (F : Type*) [Field F] :
    Fintype.card J ≤ dimOf (hilbert (⊥ : Ideal (MvPolynomial J F))) + 1 := by
  simpa [geoVars] using geoVars_dim F (Finset.univ : Finset J)

def geoCoord (U : Ideal (MvPolynomial I F)) (i : I) : MvPolynomial I F ⧸ U :=
  Ideal.Quotient.mk U (X i)

theorem geoCoord_eval (U : Ideal (MvPolynomial I F)) (j : J → I)
    (f : MvPolynomial J F) :
    aeval (geoCoord U ∘ j) f = Ideal.Quotient.mk U (rename j f) := by
  have he : aeval (geoCoord U ∘ j) =
      (Ideal.Quotient.mkₐ F U).comp (rename j : MvPolynomial J F →ₐ[F] MvPolynomial I F) := by
    ext i
    simp [geoCoord]
  rw [he]
  rfl

variable {P : A → I → F} {S : Set A}

theorem geo_projection_ideal {j : J → I}
    (hj : AlgebraicIndependent F (geoCoord (locusIdeal P S) ∘ j)) :
    locusIdeal (fun x => P x ∘ j) S = ⊥ := by
  apply le_bot_iff.mp
  apply Ideal.span_le.mpr
  rintro f ⟨⟨d,hd⟩,he⟩
  apply Ideal.mem_bot.mpr
  apply hj.eq_zero_of_aeval_eq_zero
  rw [geoCoord_eval,Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨⟨d,hd.rename_isHomogeneous⟩,fun x => ?_⟩
  rw [eval_rename]
  exact he x

theorem geo_projection_hilbert [Fintype I] [Fintype J] (P : A → I → F) (S : Set A)
    (j : J → I) (n : ℕ) :
    hilbert (locusIdeal (fun x => P x ∘ j) S) n ≤ hilbert (locusIdeal P S) n := by
  classical
  let V := evaluationSpace (fun x : S => P x) n
  let f := LinearMap.funLeft F F (fun w : Fin n → J => j ∘ w)
  have he : V.map f = evaluationSpace (fun x : S => P x ∘ j) n := by
    unfold V evaluationSpace
    rw [Submodule.map_span,← range_comp]
    rfl
  rw [hilbert_rank,hilbert_rank,← he]
  exact Int.ofNat_le.mpr (Submodule.finrank_map_le _ _)

theorem geoCoord_card_le [Finite I] [Fintype J] {j : J → I}
    (hj : AlgebraicIndependent F (geoCoord (locusIdeal P S) ∘ j)) :
    Fintype.card J ≤ dimension P S + 1 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    let _ := Fintype.ofFinite I
    have hp : ∀ n, 0 < hilbert (⊥ : Ideal (MvPolynomial J F)) n := by
      simpa [geoVars] using geoVars_pos F (Finset.univ_nonempty (α := J))
    have hn : Numerical (hilbert (⊥ : Ideal (MvPolynomial J F))) := by
      simpa [geoVars] using hilbert_numerical (geoVars_hom F (Finset.univ : Finset J))
    have he := geo_projection_hilbert P S j
    rw [geo_projection_ideal hj] at he
    exact (geo_full_dim F).trans (Nat.add_le_add_right
      (hn.dim_mono (hilbert_numerical (locus_homogeneous P S)) hp he) 1)

end
end Bogomolov
