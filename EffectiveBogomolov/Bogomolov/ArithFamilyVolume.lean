import Bogomolov.ArithFamilyDegree
import Bogomolov.ArithTraceCurve

/-! Height and actual determinant volume of a finite system. On a
fixed integral locus volume is monotone under adding regular systems
to an embedding. -/
namespace Bogomolov
open Set Filter Topology
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : Y → I → F} {R : Y → J → F} {A B : SectionFamily Y F} {S T : Set Y}

def SectionFamily.height (A : SectionFamily Y F) (x : Y) := absHeight (A.coords x)
def SectionFamily.volume (A : SectionFamily Y F) (S : Set Y) := locusVolume A.coords S

theorem SectionFamily.height_nonneg (A : SectionFamily Y F) (x : Y) : 0 ≤ A.height x :=
  absHeight_nonneg _

theorem sectionFamily_height [Fintype I] (hp : ∀ x, P x ≠ 0) (x : Y) :
    (sectionFamily P hp).height x = absHeight (P x) :=
  sectionSet_absHeight (sectionFamily P hp).sectionSet_coords x

theorem SectionFamily.height_add (A B : SectionFamily Y F) (x : Y) :
    (A+B).height x = A.height x + B.height x :=
  (sectionSet_absHeight (A.add_coords B) x).trans (outer_height (A.nonzero x) (B.nonzero x))

theorem SectionFamily.height_smul (A : SectionFamily Y F) (n : ℕ) (x : Y) :
    (n • A).height x = n*A.height x :=
  (sectionSet_absHeight (A.smul_coords n) x).trans (absHeight_tensor _ (A.nonzero x) n)

variable [IsAlgClosed F]

theorem sectionFamily_volume [Fintype I] (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) S) :
    (sectionFamily P hp).volume S = locusVolume P S :=
  (sectionSet_volume (sectionFamily P hp).sectionSet_coords.symm hp hi).symm

theorem locusVolume_nonneg [Fintype I] (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) S) : 0 ≤ locusVolume P S := by
  rw [locusVolume_formula hp hi]
  have h₀ := projectiveDegree_pos P hp hi.1
  exact mul_nonneg (by positivity)
    (projectiveMean_nonneg (fun _ => hp _) (arith_restrict_integral hi))

theorem locusVolume_scale [Fintype I] (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible Y (zariski P) S) {a : ℕ} (ha : 0 < a) :
    locusVolume (seriesPower P a) S = (a:ℝ)^(dimension P S+1)*locusVolume P S := by
  have h₀ := ((RegularSeries.refl P).power a).locus_integral hi
  have h₁ (x) : seriesPower P a x ≠ 0 := veronese_ne _ (hp x)
  have hd : dimension (seriesPower P a) S = dimension P S := (projective_veronese hp hi.1 ha).1
  have h₂ := pieceHeight_tendsto h₁ h₀ hd
  have h₃ := pieceHeight_ray_limit hp hi rfl ha
  have h₄ (n : ℕ) : pieceHeight (seriesPower P a) S n = pieceHeight P S (a*n) := by
    rw [Nat.mul_comm,pieceHeight,pieceHeight]
    have he : (fun x : S => seriesPower P a x) = fun x : S => veronese a (P x) := rfl
    rw [he,evaluation_veronese,grassHeight_reindex]
  simp_rw [h₄] at h₂
  exact (div_left_inj₀ (by positivity)).mp (tendsto_nhds_unique h₂ h₃)

theorem SectionFamily.volume_smul (hi : @IsIrreducible Y (zariski A.coords) S)
    {a : ℕ} (ha : 0 < a) :
    (a • A).volume S = (a:ℝ)^(dimension A.coords S+1)*A.volume S := by
  have h₀ := ((RegularSeries.refl A.coords).power a).locus_integral hi
  exact (sectionSet_volume (A.smul_coords a).symm
    (fun x => veronese_ne a (A.nonzero x)) h₀).symm.trans (locusVolume_scale A.nonzero hi ha)

variable [Fintype J]

theorem SectionFamily.volume_nonneg (ha : A.RegularOn R) (hi : @IsIrreducible Y (zariski R) S) :
    0 ≤ A.volume S := locusVolume_nonneg A.nonzero (ha.integral hi)

omit [IsAlgClosed F] in
theorem arith_pieceHeight_left [Fintype I] (hp : ∀ x, P x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P R)) S) (n : ℕ) :
    pieceHeight P S n ≤ pieceHeight (diagonalSeries P R) S n := by
  have h₆ := arith_restrict_integral hi
  rw [show (fun x : S => diagonalSeries P R x) =
    diagonalSeries (arith_slice P S) (arith_slice R S) from rfl] at h₆
  have hm := biHeight_monotone (P := arith_slice P S) (Q := arith_slice R S)
    (fun _ => hp _) (fun _ => hr _) h₆
    (show (n,0) ≤ (n,n) from ⟨le_rfl,Nat.zero_le _⟩)
  have ht := biHeight_ray (arith_slice P S) (arith_slice R S) 1 1 n
  rw [one_mul] at ht
  rw [biHeight_left,ht] at hm
  have he : sectionSet (diagonalSeries P R) = sectionSet (scaledDiagonal P R 1 1) := by
    rw [sectionSet_diagonal,sectionSet_scaled,pow_one,pow_one]
  rw [sectionSet_pieceHeight he]
  rw [show scaledDiagonal (arith_slice P S) (arith_slice R S) 1 1 =
    (fun x : S => scaledDiagonal P R 1 1 x) from rfl] at hm
  exact hm

omit [IsAlgClosed F] in
theorem SectionFamily.pieceHeight_le_add (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hi : @IsIrreducible Y (zariski R) S) (n : ℕ) :
    pieceHeight A.coords S n ≤ pieceHeight (A+B).coords S n := by
  have h₅ := (ha.add hb).integral hi
  rw [sectionSet_topology (A.add_coords B)] at h₅
  rw [sectionSet_pieceHeight (A.add_coords B)]
  exact arith_pieceHeight_left A.nonzero B.nonzero h₅ n

theorem SectionFamily.volume_le_add (ha : A.RegularOn R) (hb : B.RegularOn R)
    (h : A.Recovers R) (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S) :
    A.volume S ≤ (A+B).volume S := by
  have h₀ := ha.add hb
  have h₁ := h.dimension ha hr hi
  have h₂ := (h.add B).dimension h₀ hr hi
  have h₃ := pieceHeight_tendsto A.nonzero (ha.integral hi) h₁
  have h₄ := pieceHeight_tendsto (A+B).nonzero (h₀.integral hi) h₂
  apply (div_le_div_iff_of_pos_right (by positivity :
    0 < ((dimension R S+1).factorial:ℝ))).mp
  apply le_of_tendsto_of_tendsto' h₃ h₄
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pieceHeight_le_add ha hb hi n

end
end Bogomolov
