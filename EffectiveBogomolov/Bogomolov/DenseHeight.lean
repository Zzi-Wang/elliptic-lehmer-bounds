import Bogomolov.SmallLifts
import Bogomolov.AbsoluteTate
import Bogomolov.Locus
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Topology.Order

/-! Nonemptiness of the set defining the essential minimum. -/
namespace Bogomolov
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I A F : Type*} [Field F] {P : A → I → F} {S : Set A}

theorem locus_prime (hi : @IsIrreducible A (zariski P) S) :
    (locusIdeal P S).IsPrime := by
  apply (locus_homogeneous P S).isPrime_of_homogeneous_mem_or_mem
  · obtain ⟨x,hx⟩ := hi.1
    intro he
    have h := locus_eval P (show 1 ∈ locusIdeal P S by rw [he]; trivial) hx
    simp at h
  · rintro a b ⟨n,hn⟩ _ hab
    by_cases h : ∀ x ∈ S, eval (P x) a = 0
    · exact Or.inl (Ideal.subset_span ⟨⟨n,hn⟩,fun x => h x x.2⟩)
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    right
    have hb : b ∈ (locusIdeal P S).colon {a} :=
      Submodule.mem_colon_singleton.mpr (show b*a ∈ _ by rw [mul_comm]; exact hab)
    rwa [locus_colon P hi (show a.IsHomogeneous n from hn) hx h] at hb

theorem closed_locus (hc : projectivelyClosed P) (hs : @IsClosed A (zariski P) S) :
    projectivelyClosed (fun x : S => P x) := by
  intro z hn hz
  obtain ⟨x,c,he,rfl⟩ := hc z hn fun f hf => hz f ⟨hf.1,fun y => hf.2 y⟩
  have hx : x ∈ S := by
    by_contra h
    obtain ⟨d,f,hf,hm,hne⟩ := separate_form P hs h
    have hv := hz f ⟨⟨d,hf⟩,fun y => locus_eval P hm y.2⟩
    rw [hf.eval_smul] at hv
    exact mul_ne_zero (pow_ne_zero d he) hne hv
  exact ⟨⟨x,hx⟩,c,he,rfl⟩

@[instance_reducible] def subZariski (P : A → I → F) (S : Set A) : TopologicalSpace S :=
  TopologicalSpace.induced Subtype.val (zariski P)

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem dense_absHeight [Finite I] (hn : ∀ x, P x ≠ 0)
    (hc : projectivelyClosed P) (hs : @IsClosed A (zariski P) S)
    (hi : @IsIrreducible A (zariski P) S) :
    ∃ B : ℝ, @Dense S (subZariski P S) {x : S | absHeight (P x) ≤ B} := by
  let _ : TopologicalSpace A := zariski P
  have := locus_prime hi
  obtain ⟨B,hB⟩ := affine_bounded (locusIdeal P S)
  refine ⟨B, dense_iff_inter_open.mpr ?_⟩
  intro U hU hu
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hu
  obtain ⟨d,f,hf,hx',hV'⟩ := hV x hx
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp (hn x)
  have he : f * X i ∉ locusIdeal P S := by
    intro hm
    have hh := locus_eval P hm x.property
    rw [map_mul,eval_X] at hh
    exact mul_ne_zero hx' hi' hh
  obtain ⟨z,hz,hne,hsmall⟩ := hB _ he
  rw [map_mul,eval_X] at hne
  have hnz : z ≠ 0 := Function.ne_iff.mpr ⟨i,right_ne_zero_of_mul hne⟩
  obtain ⟨y,c,hc',rfl⟩ := closed_locus hc hs z hnz fun g hg =>
    hz g (Ideal.subset_span hg)
  rw [hf.eval_smul] at hne
  rw [absHeight_smul _ hc'] at hsmall
  exact ⟨y,hV' y (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),hsmall⟩

variable [AddCommGroup A] [Fintype I]

theorem KummerPresentation.dense_canonical (E : KummerPresentation P) (m : ℕ)
    (hs : @IsClosed A (zariski P) S) (hi : @IsIrreducible A (zariski P) S) :
    ∃ B : ℝ, @Dense S (subZariski P S) {x : S | canonical P m x ≤ B} := by
  let _ : TopologicalSpace S := subZariski P S
  obtain ⟨T,hT⟩ := dense_absHeight E.nonzero E.closed hs hi
  obtain ⟨C,hC⟩ := E.approx
  refine ⟨(T+(C+|absHeight (P 0)|)/3)/m,hT.mono ?_⟩
  intro x hx
  change absHeight (P x) ≤ T at hx
  have b := tate_error hC x.val 0
  simp only [iterateHeight,pow_zero,one_smul,one_mul,mul_one,abs_le] at b
  change canonical P m x ≤ (T+(C+|absHeight (P 0)|)/3)/m
  unfold canonical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  linarith [b.1]

end
end Bogomolov
