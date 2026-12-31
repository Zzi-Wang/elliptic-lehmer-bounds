import Bogomolov.GeoTanPrimitiveFamily

/-! Projection onto a transcendence basis and one additional
generic linear form gives a birational hypersurface model. Here we
produce a single denominator for agreement of the two coordinate
rings on a principal open. -/
namespace Bogomolov
open Set Module IntermediateField
noncomputable section
variable {ι J F A : Type*} [Field F] [CommRing A] [IsDomain A] [Algebra F A]

def geoTuple (z : A) (x : J → A) (i : Option J) := i.elim z x

omit [CommRing A] [IsDomain A] in
theorem geoTuple_range {V : Type*} (f : A → V) (z : A) (x : J → A) :
    range (f ∘ geoTuple z x) = range (f ∘ x) ∪ {f z} := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|h)
    · exact ⟨some i,rfl⟩
    · exact ⟨none,h.symm⟩

def GeoBirational (F : Type*) [Field F] [Algebra F A] (v : J → A) : Prop :=
  IntermediateField.adjoin F (range (algebraMap A (FractionRing A) ∘ v)) = ⊤

variable [Fintype ι] {v : ι → A}

theorem geo_general_birational [CharZero F] (hv : Algebra.adjoin F (range v) = ⊤)
    {x : J → A} (hx : IsTranscendenceBasis F x) :
    GeoGeneral fun a : ι → F => GeoBirational F (geoTuple (geoCombination v a) x) := by
  let L := FractionRing A
  let f := IsScalarTower.toAlgHom F A L
  let K := IntermediateField.adjoin F (range (f ∘ x))
  have _ : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  have hh : IsTranscendenceBasis F (algebraMap A L ∘ x) := hx.algebraMap_comp
  have _ : Algebra.IsAlgebraic K L := hh.isAlgebraic_field
  have hg : IntermediateField.adjoin F (range (f ∘ v)) = ⊤ := geo_fraction_generators hv
  refine (geo_general_primitive K hg).mono fun a ha => ?_
  have he : geoCombination (f ∘ v) a = f (geoCombination v a) := by
    simp [geoCombination,map_sum]
  rw [he] at ha
  have h' := congrArg (IntermediateField.restrictScalars F) ha
  rw [IntermediateField.restrictScalars_top] at h'
  unfold K at h'
  rw [IntermediateField.adjoin_adjoin_left] at h'
  rw [GeoBirational,geoTuple_range]
  exact h'

omit [Fintype ι] in
theorem GeoBirational.denominator {x : J → A} (h : GeoBirational F x) (a : A) :
    ∃ b : A, b ∈ Algebra.adjoin F (range x) ∧ b ≠ 0 ∧ b*a ∈ Algebra.adjoin F (range x) := by
  let L := FractionRing A
  let f := IsScalarTower.toAlgHom F A L
  have hi : Function.Injective f := IsFractionRing.injective A L
  have he : f a ∈ IntermediateField.adjoin F (range (f ∘ x)) := by
    change f a ∈ IntermediateField.adjoin F (range (algebraMap A L ∘ x))
    rw [show IntermediateField.adjoin F (range (algebraMap A L ∘ x)) = ⊤ from h]
    trivial
  rw [IntermediateField.mem_adjoin_iff_div,range_comp,← AlgHom.map_adjoin] at he
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨b,hb,rfl⟩,ha⟩ := he
  by_cases h0 : b = 0
  · have haz : a = 0 := hi (by rw [ha,h0,map_zero,div_zero,map_zero])
    exact ⟨1,Subalgebra.one_mem _,one_ne_zero,by rw [haz,mul_zero]; exact Subalgebra.zero_mem _⟩
  have h₁ : b*a = u := by
    apply hi
    rw [map_mul,mul_comm]
    exact (eq_div_iff ((map_ne_zero_iff f hi).mpr h0)).mp ha
  exact ⟨b,hb,h0,h₁.symm ▸ hu⟩

theorem GeoBirational.common_denominator {x : J → A} (h : GeoBirational F x)
    (hv : Algebra.adjoin F (range v) = ⊤) :
    ∃ b : A, b ∈ Algebra.adjoin F (range x) ∧ b ≠ 0 ∧
      ∀ a : A, ∃ n : ℕ, b^n*a ∈ Algebra.adjoin F (range x) := by
  classical
  let S := Algebra.adjoin F (range x)
  choose b hb hne hmul using fun i => h.denominator (v i)
  let g := ∏ i, b i
  have hg : g ∈ S := S.prod_mem (fun _ _ => hb _)
  refine ⟨g,hg,Finset.prod_ne_zero_iff.mpr (fun _ _ => hne _),fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin F (range v) := by rw [hv]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨1,?_⟩
    unfold g
    rw [pow_one,← Finset.prod_erase_mul _ b (Finset.mem_univ i),mul_assoc]
    exact S.mul_mem (S.prod_mem (fun _ _ => hb _)) (hmul i)
  | algebraMap a => exact ⟨0,by rw [pow_zero,one_mul]; exact S.algebraMap_mem a⟩
  | add a c _ _ ha hc =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hc
    refine ⟨m+n,?_⟩
    rw [mul_add]
    apply S.add_mem
    · rw [Nat.add_comm,pow_add,mul_assoc]
      exact S.mul_mem (S.pow_mem hg n) hm
    · rw [pow_add,mul_assoc]
      exact S.mul_mem (S.pow_mem hg m) hn
  | mul a c _ _ ha hc =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hc
    exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm]; exact S.mul_mem hm hn⟩

end
end Bogomolov