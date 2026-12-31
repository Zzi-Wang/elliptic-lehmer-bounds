import Bogomolov.ArithRelativeIndex

/-! Local datum for one adjacent pair of a discrete test. Only
the two families of complex norms, coefficient charts and local
estimates enter. No index inequality is part of this datum. -/
namespace Bogomolov
open Set Filter Topology
open scoped Pointwise
noncomputable section

universe u v w
variable {Y F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

structure LocalGaugeTest (S : Set Y) (A B : SectionFamily Y F) where
  K : Type w
  [field : Field K]
  [numberField : NumberField K]
  σ : K →+* F
  I : Type u
  J : Type v
  [leftFinite : Fintype I]
  [rightFinite : Fintype J]
  left : Y → I → F
  right : Y → J → F
  left_ne : ∀ x, left x ≠ 0
  right_ne : ∀ x, right x ≠ 0
  left_eq : sectionFamily left left_ne = A
  right_eq : sectionFamily right right_ne = B
  chart : ∀ n, SeriesChart (seriesPower (arith_slice left S) n) σ
  chart' : ∀ n, SeriesChart (seriesPower (arith_slice right S) n) σ
  gauge : ∀ n, ConjugateGauge K (Fin (powerRank (arith_slice left S) n))
  gauge' : ∀ n, ConjugateGauge K (Fin (powerRank (arith_slice right S) n))

attribute [local instance] LocalGaugeTest.field LocalGaugeTest.numberField
    LocalGaugeTest.leftFinite LocalGaugeTest.rightFinite

variable {S : Set Y} {A B : SectionFamily Y F} {δ L M : ℝ}

def LocalGaugeTest.estimates (T : LocalGaugeTest S A B) (L M δ : ℝ) : Prop :=
  ∃ a b c : ℝ, c+a+b ≤ δ ∧
    GaugeFloor T.chart T.gauge (L-a*A.degree S) ∧
    GaugeFloor T.chart' T.gauge' (M-b*B.degree S) ∧
    ∀ᶠ n in atTop, GaugeProduct (T.chart n) (T.chart' n) (T.gauge n) (T.gauge' n) c

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem sectionFamily_set {I : Type*} [Fintype I] {P : Y → I → F} {hp : ∀ x, P x ≠ 0}
    (h : sectionFamily P hp = A) : sectionSet P = sectionSet A.coords := by
  subst A
  exact (sectionFamily P hp).sectionSet_coords.symm

variable {I : Type*} [Fintype I] {R : Y → I → F}

theorem LocalGaugeTest.index {T : LocalGaugeTest S A B} (hT : T.estimates L M δ)
    (ha : A.RegularOn R) (hb : B.RegularOn R) (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) (hd : dimension R S = 1) :
    A.indexValue B S + 4*(L+M) ≤ 2*((A.degree S:ℝ)+B.degree S)*δ +
      2*((A.degree S:ℝ)-B.degree S) *
        (A.mean S - B.mean S + L/A.degree S - M/B.degree S) := by
  obtain ⟨a,b,c,hle,hf,hg,h⟩ := hT
  have h₁ := sectionFamily_set T.left_eq
  have h₂ := sectionFamily_set T.right_eq
  have h₃ : sectionSet (diagonalSeries T.left T.right) = sectionSet (A+B).coords := by
    rw [A.add_coords B,sectionSet_diagonal,sectionSet_diagonal,h₁,h₂]
  have h₄ : @IsIrreducible Y (zariski (diagonalSeries T.left T.right)) S := by
    rw [sectionSet_topology h₃]
    exact (ha.add hb).integral hi
  have hp := (sectionSet_dimension h₁ S).trans ((hA.dimension ha hr hi).trans hd)
  have hq := (sectionSet_dimension h₂ S).trans ((hB.dimension hb hr hi).trans hd)
  have h₅ := (sectionSet_dimension h₃ S).trans (((hA.add B).dimension (ha.add hb) hr hi).trans hd)
  have h₆ := gauge_family_index T.left_ne T.right_ne T.left_eq T.right_eq h₄ hp hq h₅ hf hg h
  have hpa := A.degree_pos hi.1
  have hpb := B.degree_pos hi.1
  exact h₆.trans (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity)) le_rfl)

theorem SectionFamily.relative_gauge_index {N : ℕ} {t W V ρ : ℝ}
    (ha : A.RegularOn R) (hb : B.RegularOn R) (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) (hd : dimension R S = 1)
    (hn : 0 < N) (hδ : 0 ≤ δ) (hrho : 0 ≤ ρ)
    (hρ : |(A.degree S:ℝ) - B.degree S| ≤ ρ*((A.degree S:ℝ)+B.degree S))
    (hV : (A+B).volume S ≤ V)
    (h : ∀ i, i+2 ≤ 2*N →
      let P := A.line B N (i+2)
      let Q := A.line B N i
      ∃ L M : ℝ, t ≤ L+M ∧ |L| ≤ P.degree S*W ∧ |M| ≤ Q.degree S*W ∧
        ∃ T : LocalGaugeTest S P Q, T.estimates L M δ) :
    t ≤ (1+2*ρ)*V + 2*N*((A.degree S:ℝ)+B.degree S)*δ +
      2*|(A.degree S:ℝ)-B.degree S| * W := by
  apply relative_index ha hb hA hB hr hi hd hrho hρ hV
  apply line_index ha hb hA hB hr hi hd hn hδ
  intro i hi'
  obtain ⟨L,M,ht,hL,hM,T,hT⟩ := h i hi'
  exact ⟨L,M,ht,hL,hM,LocalGaugeTest.index hT
    (line_regular ha hb _ _) (line_regular ha hb _ _)
    (line_recovers hA hB hn _) (line_recovers hA hB hn _) hr hi hd⟩

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem LocalGaugeTest.of_change (T : LocalGaugeTest S A B)
    (ha : A.RegularOn R) (hb : B.RegularOn R) (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) (hd : dimension R S = 1)
    {a b c : ℝ} (hc : c+a+b ≤ δ)
    (U : ∀ n, ConjugateGauge T.K (Fin (powerRank (arith_slice T.left S) n)))
    (V : ∀ n, ConjugateGauge T.K (Fin (powerRank (arith_slice T.right S) n)))
    (h₁ : ∀ᶠ n : ℕ in atTop, -(n:ℝ)*powerRank (arith_slice T.left S) n*a ≤
      archDetShift (T.chart n).table (U n))
    (h₂ : ∀ᶠ n : ℕ in atTop, -(n:ℝ)*powerRank (arith_slice T.right S) n*b ≤
      archDetShift (T.chart' n).table (V n))
    (h₃ : Tendsto (fun n : ℕ =>
      (archDetShift (T.chart n).table (T.gauge n)-archDetShift (T.chart n).table (U n))/(n:ℝ)^2)
      atTop (𝓝 L))
    (h₄ : Tendsto (fun n : ℕ =>
      (archDetShift (T.chart' n).table (T.gauge' n)-archDetShift (T.chart' n).table (V n))/(n:ℝ)^2)
      atTop (𝓝 M))
    (h : ∀ᶠ n in atTop, GaugeProduct (T.chart n) (T.chart' n) (T.gauge n) (T.gauge' n) c) :
    T.estimates L M δ := by
  have he := sectionFamily_set T.left_eq
  have he' := sectionFamily_set T.right_eq
  have hd₁ := (slice_dimension T.left S).trans
    ((sectionSet_dimension he S).trans ((hA.dimension ha hr hi).trans hd))
  have hd₂ := (slice_dimension T.right S).trans
    ((sectionSet_dimension he' S).trans ((hB.dimension hb hr hi).trans hd))
  have h₅ := gaugeFloor_of_change hd₁ h₁ h₃
  have h₆ := gaugeFloor_of_change hd₂ h₂ h₄
  rw [slice_degree,sectionSet_degree he] at h₅
  rw [slice_degree,sectionSet_degree he'] at h₆
  exact ⟨a,b,c,hc,h₅,h₆,h⟩

end
end Bogomolov
