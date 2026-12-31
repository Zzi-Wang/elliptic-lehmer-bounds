import Bogomolov.ArithFlagDegree

/-! An actual primitive test on a complete intersection curve. A
common extra copy of the ambient projective series keeps both graph
maps nonconstant and cancels in the degree discrepancy. -/
namespace Bogomolov
open Set
noncomputable section

variable {Y I J Z F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype Z]
    {P : Y → I → F} {Q : Y → J → F} {R : Y → Z → F}
    {d e k m : ℕ} {S T : Set Y}

def graphRestriction (R : Y → Z → F) (P : Y → I → F) (T : Set Y) :=
  diagonalSeries (arith_slice P T) (arith_slice R T)

theorem graphRestriction_curve (h : RegularSeries R P d) (hp : ∀ x, P x ≠ 0)
    (hr : ∀ x, R x ≠ 0) (ht : CurveSeries (arith_slice R T)) :
    CurveSeries (graphRestriction R P T) := by
  have hu : RegularSeries (arith_slice R T) (arith_slice P T) d :=
    h.pull (fun y : T => y.val)
  exact ⟨(hu.diagonal (RegularSeries.refl _)).irreducible ht.integral,
    (hu.diagonal_dimension (fun _ => hr _) (fun _ => hp _) ht.integral).trans ht.dim⟩

theorem graphRestriction_degree (h : RegularSeries R P d) (hp : ∀ x, P x ≠ 0)
    (hr : ∀ x, R x ≠ 0) (ht : CurveSeries (arith_slice R T)) :
    projectiveDegree (graphRestriction R P T) univ = firstDegree P R T + projectiveDegree R T := by
  have : Nonempty T := Set.nonempty_iff_univ_nonempty.mpr ht.integral.1
  have hu : RegularSeries (arith_slice R T) (arith_slice P T) d :=
    h.pull (fun y : T => y.val)
  have hg := graphRestriction_curve h hp hr ht
  unfold graphRestriction at hg ⊢
  have hp' : ∀ x, arith_slice P T x ≠ 0 := fun _ => hp _
  have hr' : ∀ x, arith_slice R T x ≠ 0 := fun _ => hr _
  obtain ⟨_,hc⟩ := hu.rational
  rw [diagonalSeries_degree hp' hr' hg.integral,hg.dim,Finset.sum_range_succ,
    Finset.sum_range_one,projectiveMixed_right hp' hr' hg.integral hc,slice_degree]
  simp [firstDegree,add_comm]

theorem graphRestriction_joint (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (ht : CurveSeries (arith_slice R T)) :
    CurveSeries (diagonalSeries (graphRestriction R P T) (graphRestriction R Q T)) := by
  let B := arith_slice R T
  have h₁ : RegularSeries B (arith_slice P T) d := h.pull (fun y : T => y.val)
  have h₂ : RegularSeries B (arith_slice Q T) e := h'.pull (fun y : T => y.val)
  have hg : RegularSeries B (graphRestriction R P T) (d+1) := h₁.diagonal (RegularSeries.refl _)
  have hf : RegularSeries B (graphRestriction R Q T) (e+1) := h₂.diagonal (RegularSeries.refl _)
  have hb (x) : B x ≠ 0 := hr _
  have hp' (x) : graphRestriction R P T x ≠ 0 := outerVector_ne (hp _) (hr _)
  have hq' (x) : graphRestriction R Q T x ≠ 0 := outerVector_ne (hq _) (hr _)
  have hi := (hg.diagonal hf).irreducible ht.integral
  have h₃ := (hg.diagonal hf).dimension_le hb (diagonal_nonzero hp' hq') ht.integral
  have h₄ := diagonalSeries_dim_left hp' hq' hi
  rw [(graphRestriction_curve h hp hr ht).dim] at h₄
  exact ⟨hi,le_antisymm (h₃.trans_eq ht.dim) h₄⟩

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem ProjectiveFlag.curve_index (hl : ProjectiveFlag R S T k m)
    (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hc : projectivelyClosed R) (hd : dimension R S = 1+k)
    (he : firstDegree P R S = firstDegree Q R S) :
    curveDifference (graphRestriction R P T) (graphRestriction R Q T) 1 1 ≤ 0 := by
  have ht : CurveSeries (arith_slice R T) := (hl.curve hr hd).1
  have hp' (x) : graphRestriction R P T x ≠ 0 := outerVector_ne (hp _) (hr _)
  have hq' (x) : graphRestriction R Q T x ≠ 0 := outerVector_ne (hq _) (hr _)
  apply curveDifference_nonpos hp' hq' (graphRestriction_curve h hp hr ht)
    (graphRestriction_curve h' hq hr ht) (graphRestriction_joint h h' hp hq hr ht)
  rw [curveDiscrepancy,graphRestriction_degree h hp hr ht,graphRestriction_degree h' hq hr ht,
    hl.first_degree (r := 0) h hp hr hc hd,hl.first_degree (r := 0) h' hq hr hc hd,he,
    sub_self]

end
end Bogomolov
