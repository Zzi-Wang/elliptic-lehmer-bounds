import Bogomolov.ArithSampleIndex

/-! A quantitative restriction estimate. A difference of two projective
series need not have degree zero on each approximating curve. The
arithmetic error is controlled by the actual degree discrepancy and
the two normalized slopes. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section
variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : X → I → F} {Q : X → J → F}

def curveDifference (P : X → I → F) (Q : X → J → F) (a b : ℝ) :=
  a^2 * curveVolume P - 2*a*b * mixedCurveVolume P Q + b^2 * curveVolume Q

def curveDiscrepancy (P : X → I → F) (Q : X → J → F) (a b : ℝ) :=
  a * (projectiveDegree P univ:ℝ) - b * projectiveDegree Q univ

def curveSlopeDifference (P : X → I → F) (Q : X → J → F) (a b : ℝ) :=
  a * curveSlope P - b * curveSlope Q

theorem curveDifference_le (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : CurveSeries P) (hj : CurveSeries Q) (hm : CurveSeries (diagonalSeries P Q))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curveDifference P Q a b ≤ 2 * curveDiscrepancy P Q a b * curveSlopeDifference P Q a b := by
  have h := curveVolume_mixed hp hq hm.integral hi.dim hj.dim hm.dim
  unfold curveDifference mixedCurveVolume curveVolume curveDiscrepancy curveSlopeDifference
  unfold curveVolume at h
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]

theorem curveDifference_nonpos (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : CurveSeries P) (hj : CurveSeries Q) (hm : CurveSeries (diagonalSeries P Q))
    {a b : ℝ} (h : curveDiscrepancy P Q a b = 0) :
    curveDifference P Q a b ≤ 0 := by
  have he : a * (projectiveDegree P univ:ℝ) + (-b) * projectiveDegree Q univ = 0 := by
    rw [neg_mul,← sub_eq_add_neg]
    exact h
  have ht := curveVolume_primitive hp hq hm.integral hi.dim hj.dim hm.dim he
  unfold curveDifference
  linarith

theorem arith_limit_control {d e s : ℕ → ℝ} {l : ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hs : IsBoundedUnder (· ≤ ·) atTop (fun n => |s n|))
    (he : Tendsto e atTop (𝓝 l)) (h : ∀ᶠ n in atTop, e n ≤ 2*d n*s n) : l ≤ 0 := by
  obtain ⟨M,hM⟩ := hs
  change ∀ᶠ n in atTop, |s n| ≤ M at hM
  have h' : Tendsto (fun n => 2*|d n| * M) atTop (𝓝 0) := by
    simpa using (hd.abs.const_mul 2).mul_const M
  apply le_of_tendsto_of_tendsto he h'
  filter_upwards [h,hM] with n hn hM
  apply hn.trans
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- A restriction is specified by projective presentations of two integral curves
and real coefficients. -/
structure CurveRestriction (X I J F : Type*) [Field F] where
  left : X → I → F
  right : X → J → F
  left_ne : ∀ x, left x ≠ 0
  right_ne : ∀ x, right x ≠ 0
  left_curve : CurveSeries left
  right_curve : CurveSeries right
  joint_curve : CurveSeries (diagonalSeries left right)
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b

variable (R : CurveRestriction X I J F)

def CurveRestriction.degree := curveDiscrepancy R.left R.right R.a R.b

def CurveRestriction.arithmetic := curveDifference R.left R.right R.a R.b

def CurveRestriction.slope := curveSlopeDifference R.left R.right R.a R.b

theorem CurveRestriction.estimate : R.arithmetic ≤ 2 * R.degree * R.slope :=
  curveDifference_le R.left_ne R.right_ne R.left_curve R.right_curve R.joint_curve
    R.a_nonneg R.b_nonneg


variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  {Y A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

theorem curve_restriction_limit (W : ∀ n, CurveRestriction (Y n) (A n) (B n) F)
    {q r : ℕ → ℝ} (hqr : ∀ᶠ n in atTop, 0 ≤ q n * r n)
    {l : ℝ} (hd : Tendsto (fun n => q n * (W n).degree) atTop (𝓝 0))
    (hs : IsBoundedUnder (· ≤ ·) atTop (fun n => |r n * (W n).slope|))
    (ha : Tendsto (fun n => q n * r n * (W n).arithmetic) atTop (𝓝 l)) :
    l ≤ 0 := by
  apply arith_limit_control hd hs ha
  filter_upwards [hqr] with n hn
  exact (mul_le_mul_of_nonneg_left (W n).estimate hn).trans_eq (by ring)

/-- Reduction of the index at L to projective curve restrictions.
Convergence of the two intersection numbers is an explicit prerequisite
of this reduction. -/
theorem TripleForm.index_of_curve_restrictions (H : TripleForm M) (L : M)
    (W : ∀ (_ : M) n, CurveRestriction (Y n) (A n) (B n) F)
    (q r : M → ℕ → ℝ)
    (hqr : ∀ x, ∀ᶠ n in atTop, 0 ≤ q x n * r x n)
    (hd : ∀ x, Tendsto (fun n => q x n * (W x n).degree) atTop (𝓝 (H.geo x L)))
    (hs : ∀ x, IsBoundedUnder (· ≤ ·) atTop (fun n => |r x n * (W x n).slope|))
    (ha : ∀ x, Tendsto (fun n => q x n * r x n * (W x n).arithmetic)
      atTop (𝓝 (H.ar x x L))) : H.IndexAt L := by
  intro x hx
  exact curve_restriction_limit (W x) (hqr x) (hx ▸ hd x) (hs x) (ha x)

end
end Bogomolov
