import Bogomolov.Hilbert
import Mathlib.Topology.Irreducible

/-! Zariski topology, dimension and projective degree, defined from homogeneous
coordinates. The degree is the eventual last nonzero finite difference of
the Hilbert function, i.e. dimension factorial times its leading coefficient. -/
open MvPolynomial Filter
namespace Bogomolov
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {I F A : Type*} [Field F] (P : A → I → F)

@[instance_reducible] def zariski : TopologicalSpace A where
  IsOpen s := ∀ x ∈ s, ∃ (d : ℕ) (f : MvPolynomial I F),
    f.IsHomogeneous d ∧ eval (P x) f ≠ 0 ∧ ∀ y, eval (P y) f ≠ 0 → y ∈ s
  isOpen_univ := fun _ _ => ⟨0,1,isHomogeneous_one I F,by simp,fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht x hx
    obtain ⟨d,f,hf,hx',hf'⟩ := hs x hx.1
    obtain ⟨e,g,hg,hx'',hg'⟩ := ht x hx.2
    refine ⟨d+e,f*g,hf.mul hg,by rw [map_mul]; exact mul_ne_zero hx' hx'',fun y hy => ?_⟩
    rw [map_mul] at hy
    exact ⟨hf' y (left_ne_zero_of_mul hy),hg' y (right_ne_zero_of_mul hy)⟩
  isOpen_sUnion := by
    rintro s hs x ⟨t,ht,hx⟩
    obtain ⟨d,f,hf,hx',hf'⟩ := hs t ht x hx
    exact ⟨d,f,hf,hx',fun y hy => ⟨t,ht,hf' y hy⟩⟩

def locusIdeal (S : Set A) : Ideal (MvPolynomial I F) :=
  Ideal.span (equations (fun x : S => P x))

def dimension (S : Set A) := dimOf (hilbert (locusIdeal P S))

def projectiveDegree (S : Set A) := degreeOf (hilbert (locusIdeal P S))

theorem basic_open {d : ℕ} {f : MvPolynomial I F} (hf : f.IsHomogeneous d) :
    @IsOpen A (zariski P) {x | eval (P x) f ≠ 0} :=
  fun _ hx => ⟨d,f,hf,hx,fun _ h => h⟩

theorem locus_homogeneous (S : Set A) :
    (locusIdeal P S).IsHomogeneous (homogeneousSubmodule I F) :=
  Ideal.homogeneous_span _ _ fun _ h => h.1

theorem locus_eval {S : Set A} {f : MvPolynomial I F}
    (hf : f ∈ locusIdeal P S) {x : A} (hx : x ∈ S) : eval (P x) f = 0 := by
  have hs : locusIdeal P S ≤ RingHom.ker (eval (P x)) :=
    Ideal.span_le.mpr fun _ h => h.2 ⟨x,hx⟩
  exact hs hf

theorem locus_antitone {S T : Set A} (hst : S ⊆ T) : locusIdeal P T ≤ locusIdeal P S :=
  Ideal.span_le.mpr fun _ hf => Ideal.subset_span
    ⟨hf.1,fun x => hf.2 ⟨x,hst x.property⟩⟩

theorem locus_colon {S : Set A} (hi : @IsIrreducible A (zariski P) S)
    {d : ℕ} {f : MvPolynomial I F} (hf : f.IsHomogeneous d)
    {x : A} (hx : x ∈ S) (hfx : eval (P x) f ≠ 0) :
    (locusIdeal P S).colon {f} = locusIdeal P S := by
  have hU := locus_homogeneous P S
  refine le_antisymm ?_ (fun _ ha => Submodule.mem_colon_singleton.mpr
    ((locusIdeal P S).mul_mem_right f ha))
  intro a ha
  apply (mem_iff_homogeneousComponent_mem hU a).mpr
  intro n
  let b := homogeneousComponent n a
  have hb : b.IsHomogeneous n := homogeneousComponent_isHomogeneous ..
  have hm : b * f ∈ locusIdeal P S := Submodule.mem_colon_singleton.mp
    (homogeneousComponent_mem_of_mem (homogeneous_colon hU hf) ha n)
  refine Ideal.subset_span ⟨⟨n,hb⟩,fun y => ?_⟩
  by_contra h
  obtain ⟨z,hz,hfz,hbz⟩ := hi.2 _ _ (basic_open P hf) (basic_open P hb)
    ⟨x,hx,hfx⟩ ⟨y,y.property,h⟩
  exact mul_ne_zero hbz hfz (by rw [← map_mul]; exact locus_eval P hm hz)

theorem separate_form {S : Set A} (hs : @IsClosed A (zariski P) S)
    {x : A} (hx : x ∉ S) :
    ∃ d, ∃ f : MvPolynomial I F, f.IsHomogeneous d ∧ f ∈ locusIdeal P S ∧ eval (P x) f ≠ 0 := by
  obtain ⟨d,f,hf,hx',hf'⟩ := hs.isOpen_compl x hx
  refine ⟨d,f,hf,Ideal.subset_span ⟨⟨d,hf⟩, fun y => ?_⟩,hx'⟩
  exact not_not.mp fun hy => hf' y hy y.property

variable [Finite I]

theorem locus_hilbert_pos (hn : ∀ x, P x ≠ 0) {S : Set A} (hs : S.Nonempty) (n : ℕ) :
    0 < hilbert (locusIdeal P S) n := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
  apply hilbert_pos_of_form (isHomogeneous_X_pow i n)
  intro he
  have h := locus_eval P he hx
  rw [map_pow, eval_X] at h
  exact pow_ne_zero n hi h

theorem projectiveDegree_pos (hn : ∀ x, P x ≠ 0) {S : Set A} (hs : S.Nonempty) :
    0 < projectiveDegree P S :=
  (hilbert_numerical (locus_homogeneous P S)).degree_pos (locus_hilbert_pos P hn hs)

theorem dimension_mono (hn : ∀ x, P x ≠ 0) {S T : Set A}
    (hs : S.Nonempty) (hst : S ⊆ T) :
    dimension P S ≤ dimension P T :=
  (hilbert_numerical (locus_homogeneous P S)).dim_mono
    (hilbert_numerical (locus_homogeneous P T)) (locus_hilbert_pos P hn hs)
    (hilbert_antitone (locus_antitone P hst))

theorem dimension_strict (hn : ∀ x, P x ≠ 0) {S T : Set A}
    (hs : S.Nonempty) (hc : @IsClosed A (zariski P) S)
    (hi : @IsIrreducible A (zariski P) T) (hst : S ⊂ T) :
    dimension P S < dimension P T := by
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset hst
  obtain ⟨d,f,hf,hm,he⟩ := separate_form P hc hx'
  have hne : f ≠ 0 := fun h => he (h ▸ map_zero _)
  exact hilbert_dim_lt (locus_homogeneous P T) (locus_homogeneous P S)
    (locus_antitone P hst.1) (locus_hilbert_pos P hn hs) hf hne hm
    (locus_colon P hi hf hx he)
end
end Bogomolov
