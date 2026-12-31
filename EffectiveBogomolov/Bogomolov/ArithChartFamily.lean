import Bogomolov.ArithArchDescent
import Bogomolov.ConeField

/-! A common totally imaginary number field for any finite
collection of projective presentations and all their powers. -/
namespace Bogomolov
open NumberField IntermediateField
noncomputable section

variable {X F I J : Type*} [Field F] [CharZero F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F} {K L : IntermediateField ℚ F}

def ChartsOver (P : X → I → F) (L : IntermediateField ℚ F) :=
  ∀ n, Nonempty (SeriesChart (seriesPower P n) L.val.toRingHom)

omit [Fintype I] in
theorem ChartsOver.mono (h : ChartsOver P K) (hle : K ≤ L) :
    ChartsOver P L := fun n => ⟨(h n).some.extend (inclusion hle).toRingHom rfl⟩

def ChartsOver.chart (h : ChartsOver P K) (n : ℕ) :
    SeriesChart (seriesPower P n) K.val.toRingHom := (h n).some

variable [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem arith_chart_field (P : X → I → F) (Q : X → J → F) :
    ∃ L : IntermediateField ℚ F, Nonempty (NumberField L) ∧ ChartsOver P L ∧
      ChartsOver Q L ∧ ChartsOver (diagonalSeries P Q) L := by
  obtain ⟨D,⟨_⟩,hd,hd'⟩ := arith_charts_pair P Q
  obtain ⟨E,⟨_⟩,he⟩ := arith_series_charts (diagonalSeries P Q)
  have : NumberField ↥(D ⊔ E : IntermediateField ℚ F) := {}
  exact ⟨D ⊔ E,⟨inferInstance⟩,(show ChartsOver P D from hd).mono le_sup_left,
    (show ChartsOver Q D from hd').mono le_sup_left,
    (show ChartsOver (diagonalSeries P Q) E from he).mono le_sup_right⟩

omit [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem arith_finite_fields {ι : Type*} (K : IntermediateField ℚ F)
    [NumberField K] (L : ι → IntermediateField ℚ F)
    (hL : ∀ i, Nonempty (NumberField (L i))) (s : Finset ι) :
    ∃ E : IntermediateField ℚ F, K ≤ E ∧ Nonempty (NumberField E) ∧ ∀ i ∈ s, L i ≤ E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K,le_rfl,⟨inferInstance⟩,by simp⟩
  | insert i s _ ih =>
    obtain ⟨E,hk,⟨_⟩,he⟩ := ih
    obtain ⟨_⟩ := hL i
    have : NumberField ↥(E ⊔ L i : IntermediateField ℚ F) := {}
    refine ⟨E ⊔ L i,hk.trans le_sup_left,⟨inferInstance⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_sup_right
    · exact (he j hj).trans le_sup_left

theorem arith_common_chart_field (K : IntermediateField ℚ F) [NumberField K]
    {ι : Type*} [Fintype ι] {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (P : ∀ i, X → I i → F) (Q : ∀ i, X → J i → F) :
    ∃ E : IntermediateField ℚ F, K ≤ E ∧ Nonempty (NumberField E) ∧ IsTotallyComplex E ∧
      ∀ i, ChartsOver (P i) E ∧ ChartsOver (Q i) E ∧
        ChartsOver (diagonalSeries (P i) (Q i)) E := by
  choose L hL h₁ h₂ h₃ using fun i => arith_chart_field (P i) (Q i)
  obtain ⟨B,h₀,⟨_⟩,hb⟩ := arith_finite_fields K L hL Finset.univ
  obtain ⟨E,he,hm,ht⟩ := complex_field_extension B
  refine ⟨E,h₀.trans he,hm,ht,fun i => ?_⟩
  have hi := (hb i (Finset.mem_univ i)).trans he
  exact ⟨(h₁ i).mono hi,(h₂ i).mono hi,(h₃ i).mono hi⟩

theorem arith_common_locus_field (K : IntermediateField ℚ F) [NumberField K]
    {ι : Type*} [Fintype ι] {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {Z : Type*} [Fintype Z] (R : X → Z → F)
    (P : ∀ i, X → I i → F) (Q : ∀ i, X → J i → F) :
    ∃ E : IntermediateField ℚ F, K ≤ E ∧ Nonempty (NumberField E) ∧ IsTotallyComplex E ∧
      ConeOver R E ∧ ∀ i, ChartsOver (P i) E ∧ ChartsOver (Q i) E ∧
        ChartsOver (diagonalSeries (P i) (Q i)) E := by
  obtain ⟨L,⟨_⟩,hl⟩ := cone_field R
  have : NumberField ↥(K ⊔ L : IntermediateField ℚ F) := {}
  obtain ⟨E,he,hm,ht,h⟩ := arith_common_chart_field (K ⊔ L) P Q
  exact ⟨E,le_sup_left.trans he,hm,ht,hl.mono (le_sup_right.trans he),h⟩

end
end Bogomolov
