import Bogomolov.ArithFamilyVolume
import Mathlib.Tactic.Abel

/-! Two-sided quantitative arithmetic index estimate for a primitive
difference on the last section of an integral surface. All the height
terms use the actual Hilbert determinants. -/
namespace Bogomolov
open Set Filter Topology
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Fintype J] {R : Y → J → F} {A B : SectionFamily Y F}
    {S T : Set Y} {k m : ℕ} {c : ℝ}

def SectionFamily.indexValue (A B : SectionFamily Y F) (S : Set Y) :=
  2*A.volume S + 2*B.volume S - (A+B).volume S

def SectionFamily.mean (A : SectionFamily Y F) (S : Set Y) :=
  projectiveMean (arith_slice A.coords S)

theorem locusVolume_curve [Fintype I] {P : Y → I → F}
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible Y (zariski P) S)
    (hd : dimension P S = 1) :
    locusVolume P S = curveVolume (arith_slice P S) := by
  have h₃ := arith_hilbert_curve (P := arith_slice P S)
    (fun _ => hp _) (arith_restrict_integral hi) ((slice_dimension P S).trans hd)
  rw [locusVolume_formula hp hi,hd,curveVolume,slice_degree,← h₃.limsup_eq]
  norm_num [projectiveMean,arith_slice]
  exact Or.inl rfl

theorem SectionFamily.volume_curve (ha : A.RegularOn R) (h : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) :
    A.volume S = curveVolume (arith_slice A.coords S) := by
  exact locusVolume_curve A.nonzero (ha.integral hi) ((h.dimension ha hr hi).trans hd)

theorem SectionFamily.index_bound (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) :
    A.indexValue B S ≤ 2*((A.degree S:ℝ)-B.degree S)*(A.mean S-B.mean S) := by
  let p := arith_slice A.coords S
  let q := arith_slice B.coords S
  have h₁ := (hA.dimension ha hr hi).trans hd
  have h₂ := (hB.dimension hb hr hi).trans hd
  have h₃ := ((hA.add B).dimension (ha.add hb) hr hi).trans hd
  have h₄ := (ha.add hb).integral hi
  have he : sectionSet (arith_slice (A+B).coords S) = sectionSet (diagonalSeries p q) :=
    Subset.antisymm (sectionSet_slice (A.add_coords B).le S)
      (sectionSet_slice (A.add_coords B).ge S)
  have h₅ := arith_restrict_integral h₄
  have h₆ : @IsIrreducible S (zariski (arith_slice (A+B).coords S)) univ := h₅
  have h₇ := (slice_dimension (A+B).coords S).trans h₃
  rw [sectionSet_topology he] at h₆
  rw [sectionSet_dimension he] at h₇
  have hp : ∀ x, p x ≠ 0 := fun _ => A.nonzero _
  have hq : ∀ x, q x ≠ 0 := fun _ => B.nonzero _
  have hp' : dimension p univ = 1 := (slice_dimension _ _).trans h₁
  have hq' : dimension q univ = 1 := (slice_dimension _ _).trans h₂
  have h₈ := curveVolume_mixed hp hq h₆ hp' hq' h₇
  have h₉ : (A+B).volume S = curveVolume (diagonalSeries p q) := by
    have h₁₂ := sectionSet_volume (A.add_coords B) (A+B).nonzero h₄
    have ht := h₄
    have hu := h₃
    rw [sectionSet_topology (A.add_coords B)] at ht
    rw [sectionSet_dimension (A.add_coords B)] at hu
    exact h₁₂.trans (locusVolume_curve (diagonal_nonzero A.nonzero B.nonzero) ht hu)
  have h₁₀ : A.mean S = curveSlope p :=
    (arith_hilbert_curve hp (arith_restrict_integral (ha.integral hi)) hp').limsup_eq
  have h₁₁ : B.mean S = curveSlope q :=
    (arith_hilbert_curve hq (arith_restrict_integral (hb.integral hi)) hq').limsup_eq
  rw [indexValue,h₉,volume_curve ha hA hr hi hd,volume_curve hb hB hr hi hd,h₁₀,h₁₁]
  change 2*curveVolume p + 2*curveVolume q - _ ≤
    2*((A.degree S:ℝ)-B.degree S)*(curveSlope p-curveSlope q)
  unfold curveVolume at h₈ ⊢
  have he₁ : A.degree S = projectiveDegree p univ := (slice_degree A.coords S).symm
  have he₂ : B.degree S = projectiveDegree q univ := (slice_degree B.coords S).symm
  rw [he₁,he₂]
  linarith

theorem SectionFamily.index_nonpos (hl : ProjectiveFlag R S T k m)
    (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hc : projectivelyClosed R) (hd : dimension R S = 1+k)
    (ht : A.trace R S = B.trace R S) : A.indexValue B T ≤ 0 := by
  have h := index_bound ha hb hA hB hr hl.integral (hl.degree hr hd).1
  rw [degree_on_flag hl ha hA hr hc hd,degree_on_flag hl hb hB hr hc hd,ht,
    sub_self,mul_zero,zero_mul] at h
  exact h

theorem SectionFamily.index_floor (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hi : @IsIrreducible Y (zariski R) S) :
    - A.indexValue B S ≤ (A+B).volume S := by
  unfold indexValue
  linarith [volume_nonneg ha hi,volume_nonneg hb hi]

theorem SparseFlag.family_bound (hl : SparseFlag R S T 1 m c) (ha : A.RegularOn R)
    (hA : A.Recovers R) (hr : ∀ x, R x ≠ 0) (hc : projectivelyClosed R)
    (hd : dimension R S = 2) :
    3*A.volume T ≤ m*((A+sectionFamily R hr).volume S +
      3*c*(A+sectionFamily R hr).degree S) := by
  have h₁ := hA.dimension ha hr hl.flag.integral
  have h₂ := (hl.flag.degree hr (r := 1) hd).1
  have h₃ := (ha.add (sectionFamily_self hr)).integral hl.flag.start_integral
  have he : sectionSet (A+sectionFamily R hr).coords = sectionSet (scaledDiagonal A.coords R 1 1) := by
    rw [SectionFamily.sectionSet_coords,SectionFamily.sections_add,sectionFamily_sections,
      sectionSet_scaled,SectionFamily.sectionSet_coords,pow_one,pow_one]
  obtain ⟨_,ha⟩ := ha
  have h := hl.axis_bound ha A.nonzero hr hc hd (h₁.trans h₂) Nat.one_pos Nat.one_pos
  rw [SectionFamily.volume,SectionFamily.volume,SectionFamily.degree,
    sectionSet_volume he (A+sectionFamily R hr).nonzero h₃,sectionSet_degree he]
  norm_num [Nat.choose] at h
  exact h

theorem SparseFlag.surface_index (hl : SparseFlag R S T 1 m c)
    (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hc : projectivelyClosed R) (hd : dimension R S = 2)
    (ht : A.trace R S = B.trace R S) :
    A.indexValue B T ≤ 0 ∧
      3*(-A.indexValue B T) ≤ m*((A+B+sectionFamily R hr).volume S +
        3*c*(A+B+sectionFamily R hr).degree S) :=
  ⟨SectionFamily.index_nonpos hl.flag ha hb hA hB hr hc hd ht,
    (mul_le_mul_of_nonneg_left (SectionFamily.index_floor ha hb hl.flag.integral)
      (by norm_num : (0:ℝ) ≤ 3)).trans (hl.family_bound (ha.add hb) (hA.add B) hr hc hd)⟩

end
end Bogomolov
