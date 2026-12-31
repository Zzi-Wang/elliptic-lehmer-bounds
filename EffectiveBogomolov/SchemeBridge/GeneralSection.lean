import SchemeBridge.GenericCut
import Bogomolov.PolynomialNull
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.SetTheory.Cardinal.Subfield

/-! Almost every complex hyperplane is regular on the homogeneous
coordinate ring, with reduced projective section. Only the closed set,
and no irreducibility of a preceding cut, is needed. -/
open Set Filter MvPolynomial Bogomolov MeasureTheory
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I A : Type*} [Fintype I]

theorem small_generators (U : Ideal (MvPolynomial I ℂ)) :
    ∃ k : Subfield ℂ, Countable k ∧ ∀ L : Subfield ℂ, k ≤ L → generatedOver L U := by
  classical
  obtain ⟨s,hfin,hs⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian U)
  let B : Set ℂ := ⋃ f ∈ s, (f.coeffs : Set ℂ)
  have hb : B.Finite := hfin.biUnion fun f _ => f.coeffs.finite_toSet
  refine ⟨Subfield.closure B,Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max B).trans (max_le
      (Cardinal.mk_le_aleph0_iff.mpr hb.countable.to_subtype) le_rfl)),fun L hL => ?_⟩
  change Ideal.span (s : Set (MvPolynomial I ℂ)) = U at hs
  unfold generatedOver
  rw [← hs]
  apply Ideal.span_mono
  intro p hp
  refine ⟨Ideal.subset_span hp,?_⟩
  change p ∈ Set.range (MvPolynomial.map (algebraMap L ℂ))
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  have he : c ∈ B := mem_iUnion₂.mpr ⟨p,hp,hc⟩
  exact ⟨⟨c,hL (Subfield.subset_closure he)⟩,rfl⟩

theorem ae_independentChart (U : Ideal (MvPolynomial I ℂ)) :
    ∀ᵐ t : I → ℂ, independentChart U t := by
  obtain ⟨k,hk,hs⟩ := small_generators U
  filter_upwards [ae_algebraicIndependent (I := I) k] with t ht
  intro i
  let D := t '' ({i}ᶜ : Set I)
  let L := IntermediateField.adjoin k D
  have hl : k ≤ L.toSubfield := fun x hx => L.algebraMap_mem ⟨x,hx⟩
  refine ⟨L.toSubfield,hs _ hl,fun j hj => ?_,?_⟩
  · exact IntermediateField.subset_adjoin k D ⟨j,hj,rfl⟩
  · have h := ht.transcendental_adjoin (s := ({i}ᶜ : Set I)) (i := i) (by simp)
    exact h.extendScalars L

theorem ae_hyper_notzero (v : I → ℂ) (hv : v ≠ 0) :
    ∀ᵐ t : I → ℂ, eval v (hyperForm t) ≠ 0 := by
  classical
  have h : hyperForm v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    intro he
    have hx : eval (Pi.single i 1) (hyperForm v) = 0 := by rw [he,map_zero]
    simp [hyperForm_eval, Pi.single_apply] at hx
    exact hi hx
  filter_upwards [ae_polynomial_nonzero h] with t ht
  simpa only [hyperForm_eval,mul_comm] using ht

variable (P : A → I → ℂ) (S : Set A)

theorem ae_hyper_regular (hn : ∀ x, P x ≠ 0) :
    ∀ᵐ t : I → ℂ, (locusIdeal P S).colon {hyperForm t} = locusIdeal P S := by
  obtain ⟨T,ht,hT⟩ := countable_hyperplane_tests P S
  have he : ∀ᵐ t : I → ℂ, ∀ x ∈ T, eval (P x) (hyperForm t) ≠ 0 :=
    (ae_ball_iff ht).mpr fun x _ => ae_hyper_notzero _ (hn x)
  exact he.mono fun t h => hT _ (hyperForm_degree t) h


theorem ae_slice_difference (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsClosed A (zariski P) S) (hne : S.Nonempty) :
    ∀ᵐ t : I → ℂ, ∀ᶠ n in atTop, hilbert (locusIdeal P S) (n+1) =
      hilbert (locusIdeal P S) n + hilbert (locusIdeal P (slice P S t)) (n+1) := by
  obtain ⟨x,hx⟩ := hne
  filter_upwards [ae_independentChart (locusIdeal P S),ae_hyper_regular P S hn,
    ae_hyper_notzero _ (hn x)] with t ht hr hv
  have hs' := generic_saturation P S hc hs ht
  have hlin := hyperForm_degree t
  have hh : (Ideal.span {hyperForm t}).IsHomogeneous (homogeneousSubmodule I ℂ) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨1,hlin⟩)
  have hl := hs'.pieces ((locus_homogeneous P S).sup hh) (locus_homogeneous P _)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hl] with n he
  have h := hilbert_cut (locus_homogeneous P S) hlin
    (show hyperForm t ≠ 0 from fun h => hv (h ▸ map_zero _)) n
  rw [hr] at h
  apply h.trans
  unfold hilbert
  rw [he]

theorem ae_slice_degree (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsClosed A (zariski P) S) (hne : S.Nonempty)
    {r : ℕ} (hr : dimension P S = r+1) :
    ∀ᵐ t : I → ℂ, dimension P (slice P S t) = r ∧
      projectiveDegree P (slice P S t) = projectiveDegree P S := by
  have hD := (hilbert_numerical (locus_homogeneous P S)).degree
  unfold dimension at hr
  rw [hr] at hD
  filter_upwards [ae_slice_difference P S hc hn hs hne] with t ht
  have h := arith_cut_diff hD ht
  simp only [Nat.cast_one,one_mul] at h
  exact arith_leading_unique h (projectiveDegree_pos P hn hne).ne'

end SchemeBridge
end
