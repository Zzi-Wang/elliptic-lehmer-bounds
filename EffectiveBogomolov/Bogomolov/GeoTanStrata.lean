import Bogomolov.GeoTanCycle

/-! Noetherian induction and a dimension drop for the singular part.
The singular remainder is a closed subset in the projective model.
No resolution or decomposition into irreducible components is an input. -/
namespace Bogomolov
open Set Topology
noncomputable section
variable {I A F : Type*} [Field F] {P : A → I → F} {S T : Set A}

theorem geo_locus_strict (hS : @IsClosed _ (zariski P) S) (ht : S ⊂ T) :
    locusIdeal P T < locusIdeal P S := by
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset ht
  obtain ⟨_,f,_,hf,hne⟩ := separate_form P hS hx'
  exact lt_of_le_not_ge (locus_antitone P ht.1) fun h => hne (locus_eval P (h hf) hx)

theorem geo_reducible_split (hS : @IsClosed _ (zariski P) S)
    (h : ¬ @IsPreirreducible _ (zariski P) S) :
    ∃ U V, U ⊂ S ∧ V ⊂ S ∧ @IsClosed _ (zariski P) U ∧
      @IsClosed _ (zariski P) V ∧ S = U ∪ V := by
  let _ := zariski P
  unfold IsPreirreducible at h
  push Not at h
  obtain ⟨U,V,hU,hV,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,he⟩ := h
  refine ⟨S \ U,S \ V,⟨sdiff_subset,fun h => (h hu).2 hu'⟩,
    ⟨sdiff_subset,fun h => (h hv).2 hv'⟩,hS.sdiff hU,hS.sdiff hV,?_⟩
  apply Subset.antisymm _ (union_subset sdiff_subset sdiff_subset)
  intro x hx
  by_cases hu : x ∈ U
  · right
    refine ⟨hx,fun hv => ?_⟩
    exact (show x ∉ S ∩ (U ∩ V) by rw [he]; exact notMem_empty x) ⟨hx,hu,hv⟩
  · exact Or.inl ⟨hx,hu⟩

variable [Finite I]

theorem geo_closed_induction (P : A → I → F) (Q : Set A → Prop)
    (hempty : Q ∅) (hunion : ∀ U V, @IsClosed _ (zariski P) U →
      @IsClosed _ (zariski P) V → Q U → Q V → Q (U ∪ V))
    (hirr : ∀ T, @IsClosed _ (zariski P) T → @IsIrreducible _ (zariski P) T →
      (∀ U ⊂ T, @IsClosed _ (zariski P) U → Q U) → Q T)
    (hS : @IsClosed _ (zariski P) S) : Q S := by
  let _ := zariski P
  have hw : WellFounded (fun U V : Set A => locusIdeal P V < locusIdeal P U) :=
    InvImage.wf (locusIdeal P) wellFounded_gt
  induction S using hw.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact hempty
    by_cases h : IsPreirreducible S
    · exact hirr S hS ⟨hs,h⟩ (fun U hu hU => ih U (geo_locus_strict hU hu) hU)
    obtain ⟨U,V,hu,hv,hU,hV,he⟩ := geo_reducible_split hS h
    rw [he]
    exact hunion U V hU hV (ih U (geo_locus_strict hU hu) hU)
      (ih V (geo_locus_strict hV hv) hV)

def geoBad (P : A → I → F) (S : Set A) :=
  @closure _ (zariski P) (S \ geoRegular P S)

omit [Finite I] in
theorem geoBad_closed (P : A → I → F) (S : Set A) :
    @IsClosed _ (zariski P) (geoBad P S) := by
  let _ := zariski P
  exact isClosed_closure

omit [Finite I] in
theorem geoBad_subset (hS : @IsClosed _ (zariski P) S) : geoBad P S ⊆ S := by
  let _ := zariski P
  exact closure_minimal sdiff_subset hS

omit [Finite I] in
theorem geoBad_union (hS : @IsClosed _ (zariski P) S) :
    geoRegularOpen P S ∪ geoBad P S = S := sdiff_union_of_subset (geoBad_subset hS)

variable [IsAlgClosed F] [CharZero F]

theorem geoBad_strict (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hS : @IsClosed _ (zariski P) S) (hi : @IsIrreducible _ (zariski P) S) :
    geoBad P S ⊂ S := by
  refine ⟨geoBad_subset hS,fun h => ?_⟩
  obtain ⟨_,ha,hb⟩ := geo_regular_meets_dense hc hn hi hS
    (show S \ geoRegular P S ⊆ S from sdiff_subset) h
  exact ha.2 hb

theorem geoBad_dim (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hS : @IsClosed _ (zariski P) S) (hi : @IsIrreducible _ (zariski P) S)
    (h : (geoBad P S).Nonempty) :
    dimension P (geoBad P S) < dimension P S :=
  dimension_strict P hn h (geoBad_closed P S) hi (geoBad_strict hc hn hS hi)

end
end Bogomolov