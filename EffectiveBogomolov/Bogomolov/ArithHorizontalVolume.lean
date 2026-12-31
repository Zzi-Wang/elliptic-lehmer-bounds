import Bogomolov.ArithHorizontalCost

/-! The stronger horizontal bound for the full determinant volume
of the sum on the final curve. This controls simultaneous degree
and slope defects in the weighted index. -/
namespace Bogomolov
open Set Filter
open scoped Pointwise
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {Q : Y → J → F} {S T : Set Y} {U : Set (Y × Y)} {D : Set S}
    {L : Y × Y → I → F} {A B Z : SectionFamily (Y × Y) F} {W : SectionFamily Y F}
    {k m m' : ℕ} {H K c c' C : ℝ}

theorem SparseFlag.square_volume (hl : SparseFlag L (T ×ˢ T) U 1 m' c')
    (ha : A.RegularOn L) (hb : B.RegularOn L) (hA : A.Recovers L)
    (hL : ∀ x, L x ≠ 0) (hc : projectivelyClosed L)
    (hw : W.split.RegularOn L) (hW : W.split.Recovers L) (hz : Z.RegularOn L)
    (hp : BoundedProjection (A+B+sectionFamily L hL+Z).coords W.split.coords C)
    (hi : @IsIrreducible Y (zariski W.coords) T) (hd : dimension W.coords T = 1) :
    (A+B).volume U ≤ m' * (2*W.degree T*W.volume T + 2*(C+c')*(W.degree T:ℝ)^2) := by
  obtain ⟨hd₁,hD⟩ := SectionFamily.split_curve_degree hi.1 hd
  have h₀ := hl.flag.start_integral
  have h₁ := (hW.dimension hw hL h₀).symm.trans hd₁
  have h₃ := hl.family_bound (ha.add hb) (hA.add B) hL hc h₁
  have h₄ := SectionFamily.projected_cost ((ha.add hb).add (sectionFamily_self hL))
    hz ((hA.add B).add _) hw hW hL h₀ h₁ hl.cost_nonneg hp
  have h₂ := h₃.trans (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _))
  rw [SectionFamily.split_curve_volume hi (hw.integral h₀) hd,hD,Int.cast_mul,
    Int.cast_ofNat,Int.cast_pow] at h₂
  linarith

theorem SparseFlag.curve_square_volume (hl : SparseFlag L (S ×ˢ S) U 1 m' c')
    (ha : A.RegularOn L) (hb : B.RegularOn L) (hA : A.Recovers L)
    (hL : ∀ x, L x ≠ 0) (hc : projectivelyClosed L)
    (hw : W.split.RegularOn L) (hW : W.split.Recovers L) (hz : Z.RegularOn L)
    (hp : BoundedProjection (A+B+sectionFamily L hL+Z).coords W.split.coords C)
    (h₀ : W.RegularOn Q) (h₁ : W.Recovers Q)
    (hq : ∀ x, Q x ≠ 0) (hi : @IsIrreducible Y (zariski Q) S) (hr : dimension Q S = 1)
    (hd : @Dense S (subZariski Q S) D) (hD : ∀ x ∈ D, W.height x ≤ H) :
    (A+B).volume U ≤ m' * (W.trace Q S:ℝ)^2 * (4*H+2*(C+c')) := by
  have ht := (h₁.dimension h₀ hq hi).trans hr
  have h₂ := hl.square_volume ha hb hA hL hc hw hW hz hp (h₀.integral hi) ht
  rw [SectionFamily.trace_curve h₀ h₁ hq hi hr]
  obtain ⟨_,h₀⟩ := h₀
  have h₃ := h₀.locusVolume_dense W.nonzero hi hd hD
  rw [ht,Nat.cast_one] at h₃
  change W.volume S ≤ (1+1)*W.degree S*H at h₃
  have hpos := W.degree_pos hi.1
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (m':ℝ)*2*W.degree S by positivity)]

theorem SparseFlag.horizontal_volume (hf : SparseFlag Q S T k m c)
    (hl : SparseFlag L (T ×ˢ T) U 1 m' c')
    (ha : A.RegularOn L) (hb : B.RegularOn L) (hA : A.Recovers L)
    (hL : ∀ x, L x ≠ 0) (hc : projectivelyClosed L)
    (hw : W.split.RegularOn L) (hW : W.split.Recovers L) (hz : Z.RegularOn L)
    (hp : BoundedProjection (A+B+sectionFamily L hL+Z).coords W.split.coords C)
    (h₀ : W.RegularOn Q) (h₁ : W.Recovers Q)
    (hq : ∀ x, Q x ≠ 0) (hq' : projectivelyClosed Q) (hr : dimension Q S = 1+k)
    (hd : @Dense S (subZariski Q S) D)
    (hD : ∀ x ∈ D, W.height x ≤ H ∧ absHeight (Q x) ≤ K) :
    (A+B).volume U ≤ m' * (m:ℝ)^2 * (W.trace Q S:ℝ)^2 *
      (12 * (H+((1+k:ℕ):ℝ)*W.trace Q S/projectiveDegree Q S*(K+c)) + 2*(C+c')) := by
  have ht := (h₁.dimension h₀ hq hf.flag.integral).trans (hf.flag.degree hq hr).1
  have h₂ := hl.square_volume ha hb hA hL hc hw hW hz hp (h₀.integral hf.flag.integral) ht
  have h₃ := SectionFamily.degree_on_flag hf.flag h₀ h₁ hq hq' hr
  have hpos := W.degree_pos hf.flag.integral.1
  rw [h₃] at hpos h₂
  have hpos' : 0 < W.trace Q S :=
    pos_of_mul_pos_right hpos (Int.natCast_nonneg _)
  obtain ⟨_,h₀⟩ := h₀
  have h₄ := hf.trace_curve h₀ W.nonzero hq hq' hr ht hpos' hd hD
  change W.volume T ≤ 6*m*W.trace Q S *
    (H + ((1+k:ℕ):ℝ)*W.trace Q S/projectiveDegree Q S*(K+c)) at h₄
  simp only [Int.cast_mul,Int.cast_natCast] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ (m':ℝ)*2*m*W.trace Q S by positivity)]

end
end Bogomolov
