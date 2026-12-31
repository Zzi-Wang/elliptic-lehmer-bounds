import Bogomolov.ArithVolumeCompare
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! Finite generating sets of global sections, with pointwise
multiplication. Repetition of a generator has no effect. -/
namespace Bogomolov
open Set Module
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

def sectionSet (P : Y → I → F) : Set (Y → F) := range (fun i x => P x i)

theorem sectionSet_diagonal (P : Y → I → F) (Q : Y → J → F) :
    sectionSet (diagonalSeries P Q) = sectionSet P * sectionSet Q := by
  ext z
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,mem_range_self i,_,mem_range_self j,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩

theorem sectionSet_power (P : Y → I → F) (n : ℕ) :
    sectionSet (seriesPower P n) = sectionSet P ^ n := by
  ext z
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨fun j x => P x (i j),fun j => mem_range_self (i j),?_⟩
    funext x
    rw [Finset.prod_apply]
    rfl
  · rintro ⟨f,hf,rfl⟩
    choose i hi using fun j => (show ∃ i, (fun x => P x i) = f j from hf j)
    refine ⟨i,?_⟩
    funext x
    rw [Finset.prod_apply]
    exact Finset.prod_congr (s₁ := Finset.univ) rfl fun j _ => congrFun (hi j) x

theorem sectionSet_scaled (P : Y → I → F) (Q : Y → J → F) (a b : ℕ) :
    sectionSet (scaledDiagonal P Q a b) = sectionSet P ^ a * sectionSet Q ^ b := by
  rw [scaledDiagonal,sectionSet_diagonal,sectionSet_power,sectionSet_power]

omit [Field F] in
theorem sectionSet_select (h : sectionSet P ⊆ sectionSet Q) :
    ∃ u : I → J, ∀ x i, P x i = Q x (u i) := by
  choose u hu using fun i =>
    (show ∃ j, (fun y => Q y j) = fun y => P y i from h (Set.mem_range_self i))
  exact ⟨u,fun x i => (congrFun (hu i) x).symm⟩

omit [Field F] in
theorem sectionSet_slice (h : sectionSet P ⊆ sectionSet Q) (S : Set Y) :
    sectionSet (arith_slice P S) ⊆ sectionSet (arith_slice Q S) := by
  obtain ⟨u,hu⟩ := sectionSet_select h
  rintro _ ⟨i,rfl⟩
  exact ⟨u i,funext fun x => (hu x i).symm⟩

theorem sectionSet_linear (h : sectionSet P = sectionSet Q) :
    linearSeries P = linearSeries Q := congrArg (Submodule.span F) h

theorem sectionSet_regular (h : sectionSet P ⊆ sectionSet Q) : RegularSeries Q P 1 := by
  intro x
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  rw [one_mul,pow_one]
  exact Submodule.subset_span (h (mem_range_self i))

variable [Fintype I] [Fintype J]

theorem sectionSet_topology (h : sectionSet P = sectionSet Q) : zariski P = zariski Q :=
  TopologicalSpace.ext (funext fun U => propext
    ⟨continuous_def.mp (sectionSet_regular h.le).continuous U,
      continuous_def.mp (sectionSet_regular h.ge).continuous U⟩)

theorem sectionSet_hilbert (h : sectionSet P = sectionSet Q) (S : Set Y) :
    hilbert (locusIdeal P S) = hilbert (locusIdeal Q S) := by
  have he := sectionSet_linear (Set.Subset.antisymm
    (sectionSet_slice h.le S) (sectionSet_slice h.ge S))
  have hl : hilbert (locusIdeal (arith_slice P S) univ) =
      hilbert (locusIdeal (arith_slice Q S) univ) := by
    funext n
    rw [← powerRank_hilbert,← powerRank_hilbert,powerRank_series,powerRank_series,he]
  exact (arith_restrict_hilbert P S).symm.trans (hl.trans (arith_restrict_hilbert Q S))

theorem sectionSet_dimension (h : sectionSet P = sectionSet Q) (S : Set Y) :
    dimension P S = dimension Q S := congrArg dimOf (sectionSet_hilbert h S)

theorem sectionSet_degree (h : sectionSet P = sectionSet Q) (S : Set Y) :
    projectiveDegree P S = projectiveDegree Q S := congrArg degreeOf (sectionSet_hilbert h S)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem sectionSet_absHeight (h : sectionSet P = sectionSet Q) (x : Y) :
    absHeight (P x) = absHeight (Q x) := by
  obtain ⟨u,hu⟩ := sectionSet_select h.le
  obtain ⟨v,hv⟩ := sectionSet_select h.ge
  exact le_antisymm ((congrArg absHeight (show P x = Q x ∘ u from funext (hu x))).le.trans
    (absHeight_select _ _)) ((congrArg absHeight (show Q x = P x ∘ v from funext (hv x))).le.trans
      (absHeight_select _ _))

theorem sectionSet_grass_le (h : sectionSet P ⊆ sectionSet Q) :
    grassHeight (Submodule.span F (range P)) ≤ grassHeight (Submodule.span F (range Q)) := by
  obtain ⟨u,hu⟩ := sectionSet_select h
  have he : P = LinearMap.funLeft F F u ∘ Q := funext fun x => funext (hu x)
  rw [he,Set.range_comp,← Submodule.map_span]
  exact grassHeight_projection _ _

theorem sectionSet_pieceHeight (h : sectionSet P = sectionSet Q) (S : Set Y) (n : ℕ) :
    pieceHeight P S n = pieceHeight Q S n := by
  have ht := Set.Subset.antisymm (sectionSet_slice h.le S) (sectionSet_slice h.ge S)
  have he : sectionSet (seriesPower (arith_slice P S) n) =
      sectionSet (seriesPower (arith_slice Q S) n) := by rw [sectionSet_power,sectionSet_power,ht]
  exact le_antisymm (sectionSet_grass_le he.le) (sectionSet_grass_le he.ge)

omit [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem sectionSet_nonzero (h : sectionSet P ⊆ sectionSet Q)
    (hp : ∀ x, P x ≠ 0) (x : Y) : Q x ≠ 0 := by
  obtain ⟨u,hu⟩ := sectionSet_select h
  intro hz
  exact hp x (funext fun i => (hu x i).trans (congrFun hz (u i)))

theorem sectionSet_volume [IsAlgClosed F] (h : sectionSet P = sectionSet Q)
    (hp : ∀ x, P x ≠ 0) {S : Set Y} (hi : @IsIrreducible Y (zariski P) S) :
    locusVolume P S = locusVolume Q S := by
  have h₁ := pieceHeight_tendsto hp hi rfl
  have h₂ := pieceHeight_tendsto (sectionSet_nonzero h.le hp) (S := S)
    (by rw [← sectionSet_topology h];exact hi) (sectionSet_dimension h S).symm
  simp_rw [sectionSet_pieceHeight h] at h₁
  exact (div_left_inj₀ (by positivity)).mp (tendsto_nhds_unique h₁ h₂)

variable {Z : Type*} {R : Y → Z → F} {d : ℕ}

omit [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem sectionSet_regular_right (h : sectionSet P ⊆ sectionSet Q)
    (hr : RegularSeries R Q d) : RegularSeries R P d := by
  obtain ⟨u,hu⟩ := sectionSet_select h
  intro x
  obtain ⟨c,hc,he⟩ := hr x
  exact ⟨c,hc,fun i => by rw [show (fun y => P y i) = fun y => Q y (u i) from
    funext fun y => hu y i];exact he _⟩

omit [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem sectionSet_regular_left (h : sectionSet P = sectionSet Q)
    (hr : RegularSeries P R d) : RegularSeries Q R d := by
  unfold RegularSeries at *
  rwa [← sectionSet_linear h]

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem sectionSet_firstDegree [Fintype Z] (h : sectionSet P = sectionSet Q) (R : Y → Z → F)
    (S : Set Y) : firstDegree P R S = firstDegree Q R S := by
  have ht := Set.Subset.antisymm (sectionSet_slice h.le S) (sectionSet_slice h.ge S)
  have h₁ : sectionSet (diagonalSeries (arith_slice P S) (arith_slice R S)) =
      sectionSet (diagonalSeries (arith_slice Q S) (arith_slice R S)) := by
    rw [sectionSet_diagonal,sectionSet_diagonal,ht]
  have h₂ : biRank (arith_slice P S) (arith_slice R S) =
      biRank (arith_slice Q S) (arith_slice R S) := by
    funext k
    rw [biRank,biRank,sectionSet_linear ht]
  rw [firstDegree,firstDegree,projectiveMixed,projectiveMixed,h₂,sectionSet_dimension h₁]

end
end Bogomolov
