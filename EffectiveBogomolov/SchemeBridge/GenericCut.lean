import SchemeBridge.GenericChart
import Bogomolov.PrimeLocus
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
open MvPolynomial Set Filter Bogomolov
noncomputable section
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I A F : Type*} [Field F] (P : A → I → F) (S : Set A)

theorem locus_radical : (locusIdeal P S).IsRadical := by
  intro f hf
  have h := locus_homogeneous P S
  apply (mem_iff_homogeneousComponent_mem h _).mpr
  intro n
  obtain ⟨m,hm⟩ := homogeneousComponent_mem_of_mem h.radical hf n
  refine Ideal.subset_span ⟨⟨n,homogeneousComponent_isHomogeneous ..⟩,fun x => ?_⟩
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ m).symm.trans (locus_eval P hm x.prop))

variable [Fintype I]

def hyperForm (t : I → F) : MvPolynomial I F := ∑ i, C (t i) * X i

theorem hyperForm_degree (t : I → F) : (hyperForm t).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..)

theorem hyperForm_eval (t x : I → F) : eval x (hyperForm t) = ∑ i, t i * x i := by
  simp [hyperForm]

def slice (t : I → F) : Set A := {x ∈ S | eval (P x) (hyperForm t) = 0}

theorem slice_closed (t : I → F) (hs : @IsClosed A (zariski P) S) :
    @IsClosed A (zariski P) (slice P S t) := by
  let _ := zariski P
  change IsClosed (S ∩ {x | eval (P x) (hyperForm t) = 0})
  apply hs.inter
  apply isOpen_compl_iff.mp
  exact basic_open P (hyperForm_degree t)

def independentChart (U : Ideal (MvPolynomial I F)) (t : I → F) : Prop :=
  ∀ i : I, ∃ k : Subfield F, generatedOver k U ∧
    (∀ j, j ≠ i → t j ∈ k) ∧ Transcendental k (t i)

theorem hyperForm_local (t : I → F) (i : I) (k : Subfield F)
    (hs : ∀ j, j ≠ i → t j ∈ k) :
    ∃ p : MvPolynomial I F, overField k p ∧ hyperForm t = C (t i) * X i - p := by
  classical
  let w : I → k := fun j => if h : j = i then 0 else ⟨t j,hs j h⟩
  refine ⟨-∑ j ∈ Finset.univ.erase i, C (t j) * X j,
    ⟨-∑ j ∈ Finset.univ.erase i, C (w j) * X j,?_⟩,?_⟩
  · rw [map_neg,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul,map_C,map_X]
    simp [w,(Finset.mem_erase.mp hj).1]
    rfl
  · rw [sub_neg_eq_add,Finset.add_sum_erase _ (fun j => C (t j)*X j) (Finset.mem_univ i)]
    rfl

variable [IsAlgClosed F] [CharZero F]

omit [CharZero F] in
theorem slice_radical_mem (hc : projectivelyClosed P) (hs : @IsClosed A (zariski P) S)
    (t : I → F) {f : MvPolynomial I F} {d : ℕ} (hf : f.IsHomogeneous d)
    (he : f ∈ locusIdeal P (slice P S t)) (i : I) :
    X i * f ∈ (locusIdeal P S ⊔ Ideal.span {hyperForm t}).radical := by
  let U := locusIdeal P S ⊔ Ideal.span {hyperForm t}
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := F),mem_vanishingIdeal_iff]
  intro v hv
  have hh {p} (hp : p ∈ U) : eval v p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hv p hp
  rw [aeval_eq_eval,map_mul,eval_X]
  by_cases hz : v = 0
  · simp [hz]
  obtain ⟨x,c,hc',rfl⟩ := closed_locus hc hs v hz
    (fun _ h => hh ((le_sup_left : locusIdeal P S ≤ U) (Ideal.subset_span h)))
  have ht := hh ((le_sup_right : Ideal.span {hyperForm t} ≤ U) (Ideal.subset_span rfl))
  rw [(hyperForm_degree t).eval_smul] at ht
  have hx : x.val ∈ slice P S t :=
    ⟨x.prop,(mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hc')⟩
  rw [hf.eval_smul,locus_eval P he hx,mul_zero,mul_zero]

theorem generic_saturation (hc : projectivelyClosed P) (hs : @IsClosed A (zariski P) S)
    {t : I → F} (h : independentChart (locusIdeal P S) t) :
    GradedSaturation (locusIdeal P S ⊔ Ideal.span {hyperForm t}) (locusIdeal P (slice P S t)) := by
  apply gradedSaturation_of_variable_powers
  · apply sup_le (locus_antitone P (show slice P S t ⊆ S from fun _ h => h.1))
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr
      (Ideal.subset_span ⟨⟨1,hyperForm_degree t⟩,fun x => x.prop.2⟩)
  intro f hf d hd i
  have hv := slice_radical_mem P S hc hs t hd hf i
  obtain ⟨k,hk,hs',ht⟩ := h i
  obtain ⟨p,hp,he⟩ := hyperForm_local t i k hs'
  rw [he] at hv ⊢
  obtain ⟨n,hn⟩ := generic_chart_power ht (locus_radical P S) hk hp
    (show overField k (X i : MvPolynomial I F) from ⟨X i,map_X _ i⟩) hv
  exact ⟨n+1,by rw [pow_succ,mul_assoc]; exact hn⟩

end SchemeBridge
end
