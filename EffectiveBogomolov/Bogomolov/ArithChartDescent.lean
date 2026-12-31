import Bogomolov.ArithChartField
import Bogomolov.ArithConeSlope
import Mathlib.FieldTheory.Galois.Infinite

/-! Simultaneous descent of all Veronese linear series to one
number field. One finite set of equations suffices, even for point
families not closed in projective space. -/
namespace Bogomolov
open Set Module MvPolynomial Matrix
noncomputable section
variable {I X F K : Type*} [Field F] [Field K] [Fintype I]
    (P : X → I → F)

theorem arith_chart_independent {a : MinorRows P} (ha : chartMinor P a ≠ 0) :
    LinearIndependent F (fun j x => P x (a j)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft F F (sectionSample P))
  change LinearIndependent F (chartMatrix P a).col
  exact Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha))

theorem arith_chart_coefficients {a : MinorRows P} (ha : chartMinor P a ≠ 0) :
    ∃ v : Fin (arithRank P) → I → F, ∀ i, ∀ z ∈ Submodule.span F (Set.range P),
      z i = ∑ j, v j i * z (a j) := by
  refine ⟨fun j i => (chartMinor P a)⁻¹ * sectionCoordinates P (fun x => P x i) (a,j),
    fun i z hz => ?_⟩
  have h := section_interpolate_span (coordinate_section P i) (f := LinearMap.proj i)
    (fun _ => rfl) hz a
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← h,mul_comm _ (chartMinor P a),inv_mul_cancel_left₀ ha]
  rfl

theorem arith_chart_descent [Algebra K F] [IsGalois K F]
    (hs : ∀ σ : F ≃ₐ[K] F, ∀ x, σ ∘ P x ∈ Submodule.span F (Set.range P)) :
    Nonempty (SeriesChart P (algebraMap K F)) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (chartMinor_nonzero P)
  obtain ⟨v,hv⟩ := arith_chart_coefficients P ha
  let b (j : Fin (arithRank P)) := fun x => P x (a j)
  have hi : LinearIndependent F b := arith_chart_independent P ha
  have he (i : I) :
      (fun x => P x i) = Fintype.linearCombination F b (fun j => v j i) := by
    funext x
    rw [Fintype.linearCombination_apply,Finset.sum_apply]
    exact hv i _ (Submodule.subset_span (Set.mem_range_self _))
  have hg (σ : F ≃ₐ[K] F) (i : I) :
      (fun x => P x i) = Fintype.linearCombination F b (fun j => σ (v j i)) := by
    funext x
    have h := congrArg σ (hv i _ (hs σ.symm x))
    simp only [Function.comp_apply,map_sum,map_mul,AlgEquiv.apply_symm_apply] at h
    rw [Fintype.linearCombination_apply,Finset.sum_apply]
    exact h
  have hK (j : Fin (arithRank P)) (i : I) : v j i ∈ Set.range (algebraMap K F) := by
    apply IntermediateField.mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed (k := K) _).mpr
    intro σ
    exact congrFun ((linearIndependent_iff_injective_fintypeLinearCombination.mp hi)
      ((hg σ i).symm.trans (he i))) j
  choose w hw using hK
  refine ⟨⟨b,w,hi,fun j => coordinate_section P _,fun i => ?_⟩⟩
  rw [he,Fintype.linearCombination_apply]
  simp only [hw]

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [IsAlgClosed F] in
theorem arith_cone_field (P : X → I → F) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧
      ∀ σ : F ≃ₐ[K] F, ∀ x, ∀ p ∈ locusIdeal P univ, eval (σ ∘ P x) p = 0 := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (locusIdeal P univ)
  let S := ⋃ p ∈ (s : Set (MvPolynomial I F)), p.coeff '' (p.support : Set (I →₀ ℕ))
  have hS : S.Finite := s.finite_toSet.biUnion fun p _ => p.support.finite_toSet.image _
  let K := IntermediateField.adjoin ℚ S
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  refine ⟨K,⟨{}⟩,?_⟩
  intro σ x
  have hmap (p : MvPolynomial I F) (hp : p ∈ s) :
      MvPolynomial.map σ.toRingEquiv.toRingHom p = p := by
    ext d
    rw [coeff_map]
    by_cases hd : d ∈ p.support
    · have h : p.coeff d ∈ K := IntermediateField.subset_adjoin ℚ S <|
        Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,⟨d,hd,rfl⟩⟩⟩
      exact σ.commutes ⟨p.coeff d,h⟩
    · rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_not] at hd
      rw [hd,map_zero]
  have hker : locusIdeal P univ ≤ RingHom.ker (eval (σ ∘ P x)) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro p hp
    have hh := MvPolynomial.map_eval σ.toRingEquiv.toRingHom (P x) p
    rw [hmap p hp,locus_eval P (hs ▸ Ideal.subset_span hp) (mem_univ x),map_zero] at hh
    exact RingHom.mem_ker.mpr hh.symm
  exact fun _ hp => RingHom.mem_ker.mp (hker hp)


theorem arith_series_charts (P : X → I → F) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧
      ∀ n : ℕ, Nonempty (SeriesChart (seriesPower P n) (algebraMap K F)) := by
  obtain ⟨K,hK,h⟩ := arith_cone_field P
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : Normal K F := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois K F := IsGalois.mk
  refine ⟨K,hK,fun n => arith_chart_descent _ ?_⟩
  intro σ x
  have he : σ ∘ seriesPower P n x = veronese n (σ ∘ P x) := by
    funext i
    rw [Function.comp_apply,seriesPower,veronese,veronese,map_prod]
    rfl
  rw [he]
  exact cone_evaluation (h σ x) n

end
end Bogomolov
