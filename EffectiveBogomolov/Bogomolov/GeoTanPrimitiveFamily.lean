import Bogomolov.GeoTanGeneral

/-! A primitive element for a finite extension can be chosen as a
general linear combination of generators over the smaller ground
field. There are only finitely many proper intermediate fields. -/
namespace Bogomolov
open Set Module IntermediateField
noncomputable section

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Fintype ι]
    {v : ι → L}

omit [Fintype ι] in
theorem geo_field_generators (K : IntermediateField F L)
    (h : IntermediateField.adjoin F (range v) = ⊤) :
    IntermediateField.adjoin K (range v) = ⊤ := by
  apply top_unique
  intro x _
  have h' : IntermediateField.adjoin F (range v) ≤
      (IntermediateField.adjoin K (range v)).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin K _)
  exact h' (show x ∈ IntermediateField.adjoin F (range v) by rw [h]; trivial)

theorem geo_finite_extension (K : IntermediateField F L)
    [Algebra.IsAlgebraic K L] (h : IntermediateField.adjoin F (range v) = ⊤) :
    FiniteDimensional K L := by
  have _ := (finite_range v).to_subtype
  have hd : FiniteDimensional K (IntermediateField.adjoin K (range v)) :=
    IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  rw [geo_field_generators K h] at hd
  exact Module.Finite.of_surjective
    (IntermediateField.topEquiv (F := K) (E := L)).toLinearMap IntermediateField.topEquiv.surjective

theorem geo_general_primitive [CharZero F] (K : IntermediateField F L)
    [Algebra.IsAlgebraic K L] (h : IntermediateField.adjoin F (range v) = ⊤) :
    GeoGeneral (fun a : ι → F => IntermediateField.adjoin K {geoCombination v a} = ⊤) := by
  have _ := geo_finite_extension K h
  have _ := Field.finite_intermediateField_of_exists_primitive_element K L
    (Field.exists_primitive_element K L)
  let S := {U : IntermediateField K L | U ≠ ⊤}
  have hh (U : S) : GeoGeneral (fun a : ι → F => geoCombination v a ∉ U.val) := by
    have hn : ∃ i, v i ∉ U.val := by
      by_contra! he
      apply U.prop
      apply top_unique
      rw [← geo_field_generators K h]
      exact IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr he)
    obtain ⟨i,hi⟩ := hn
    exact geo_general_avoid v (U.val.restrictScalars F).toSubalgebra.toSubmodule (j := i) hi
  refine (geo_general_finite hh).mono ?_
  intro a ha
  by_contra hn
  exact ha ⟨_,hn⟩ (IntermediateField.subset_adjoin K _ (mem_singleton _))

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra A L] [IsFractionRing A L] [IsScalarTower F A L]

omit [Fintype ι] [IsDomain A] in
theorem geo_fraction_generators {v : ι → A}
    (h : Algebra.adjoin F (range v) = ⊤) :
    IntermediateField.adjoin F (range (algebraMap A L ∘ v)) = ⊤ := by
  let K := IntermediateField.adjoin F (range (algebraMap A L ∘ v))
  let f := IsScalarTower.toAlgHom F A L
  have hm (a : A) : algebraMap A L a ∈ K := by
    have hsub : Algebra.adjoin F (range v) ≤ K.toSubalgebra.comap f := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin F _ (mem_range_self i)
    exact hsub (show a ∈ Algebra.adjoin F (range v) by rw [h]; trivial)
  apply top_unique
  intro z _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact K.div_mem (hm x) (hm y)

end
end Bogomolov