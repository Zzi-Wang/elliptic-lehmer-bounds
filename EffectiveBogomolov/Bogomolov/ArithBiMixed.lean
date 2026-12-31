import Bogomolov.ArithBiRational
import Bogomolov.MixedDegree

/-! Geometric mixed degrees from the bihomogeneous coordinate ring.
The coefficient with index i has i factors of the first polarization.
Both endpoint identities hold when the other presentation is rational
in the given one. -/
namespace Bogomolov
open Set Filter Finset
noncomputable section
variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F}

def projectiveMixed (P : Y → I → F) (Q : Y → J → F) (i : ℕ) : ℤ :=
  mixedLead (biRank P Q) i (dimension (diagonalSeries P Q) univ - i)

omit [Fintype I] [Fintype J] in
theorem diagonal_nonzero (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (y : Y) :
    diagonalSeries P Q y ≠ 0 := outerVector_ne (hp y) (hq y)

theorem projectiveMixed_nonneg (P : Y → I → F) (Q : Y → J → F) (i : ℕ) :
    0 ≤ projectiveMixed P Q i := mixedLead_nonneg _ _ _ _

theorem projectiveMixed_left (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {d : ℕ} {c : Y → F} (hr : RationalSeries P Q d c) :
    projectiveMixed P Q (dimension (diagonalSeries P Q) univ) = projectiveDegree P univ := by
  rw [projectiveMixed,Nat.sub_self,hr.dimension_eq hp hq hi,hr.left_lead hp hq hi]

theorem projectiveMixed_right (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {d : ℕ} {c : Y → F} (hr : RationalSeries Q P d c) :
    projectiveMixed P Q 0 = projectiveDegree Q univ := by
  have hj := hi
  rw [diagonalSeries_swap] at hj
  rw [projectiveMixed,Nat.sub_zero,diagonalSeries_swap_dim,hr.dimension_eq hq hp hj,
    hr.right_lead hp hq hi]

theorem diagonalSeries_degree (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    let r := dimension (diagonalSeries P Q) univ
    projectiveDegree (diagonalSeries P Q) univ =
      ∑ i ∈ range (r+1), (r.choose i:ℤ)*projectiveMixed P Q i := by
  intro r
  have he : biRank P Q ∘ gridRay (1,1) =
      hilbert (locusIdeal (diagonalSeries P Q) univ) := by
    funext n
    simp only [Function.comp_apply,gridRay,one_mul,biRank_diagonal]
  have h := (biRank_order hp hq hi).ray (d := (1,1)) Nat.one_pos Nat.one_pos
  rw [he] at h
  have h' := (hilbert_numerical (locus_homogeneous (diagonalSeries P Q) univ)).degree
  obtain ⟨_,h₁,h₂⟩ := (h'.and h).exists
  refine (h₁.symm.trans h₂).trans ?_
  simp only [gridLead,Nat.cast_one,one_pow,mul_one,projectiveMixed,r]

theorem scaledDiagonal_formula (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let r := dimension (diagonalSeries P Q) univ
    (projectiveDegree (scaledDiagonal P Q a b) univ:ℝ) =
      b^r * mixedPolynomial r (fun i => projectiveMixed P Q i) ((a:ℝ)/b) := by
  intro r
  rw [scaledDiagonal_degree hp hq hi ha hb,gridLead,mixedPolynomial,Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hbi : (b:ℝ)^r = (b:ℝ)^i * (b:ℝ)^(r-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [hbi,div_pow,projectiveMixed]
  change (r.choose i : ℝ) * a^i * (b:ℝ)^(r-i) * _ = _
  field_simp


theorem curve_degree_add (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hd : dimension (diagonalSeries P Q) univ = 1)
    {d e : ℕ} {c u : Y → F} (hr : RationalSeries P Q d c) (hs : RationalSeries Q P e u) :
    projectiveDegree (diagonalSeries P Q) univ =
      projectiveDegree P univ + projectiveDegree Q univ := by
  have h := projectiveMixed_left hp hq hi hr
  rw [hd] at h
  rw [diagonalSeries_degree hp hq hi]
  rw [hd,Finset.sum_range_succ,Finset.sum_range_one,projectiveMixed_right hp hq hi hs,h]
  simp [add_comm]

theorem surface_degree_add (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hd : dimension (diagonalSeries P Q) univ = 2)
    {d e : ℕ} {c u : Y → F} (hr : RationalSeries P Q d c) (hs : RationalSeries Q P e u) :
    projectiveDegree (diagonalSeries P Q) univ =
      projectiveDegree P univ + 2 * projectiveMixed P Q 1 + projectiveDegree Q univ := by
  have h := projectiveMixed_left hp hq hi hr
  rw [hd] at h
  rw [diagonalSeries_degree hp hq hi]
  rw [hd,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
    projectiveMixed_right hp hq hi hs,h,Nat.choose_zero_right,Nat.choose_self]
  norm_num
  ring

theorem scaledDiagonal_bound (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {r : ℕ} (hd : dimension (diagonalSeries P Q) univ = r) (hr : 0 < r)
    (hpos : ∀ i ≤ r, 0 < projectiveMixed P Q i)
    (hlc : ∀ i, i+2 ≤ r → projectiveMixed P Q i * projectiveMixed P Q (i+2) ≤
      projectiveMixed P Q (i+1)^2)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (htrace : (a:ℝ)/b * projectiveMixed P Q 1 / projectiveMixed P Q 0 ≤ 2 / r) :
    (projectiveDegree (scaledDiagonal P Q a b) univ:ℝ) / (b:ℝ)^r ≤
      Real.exp 2 * projectiveMixed P Q 0 := by
  rw [scaledDiagonal_formula hp hq hi ha hb]
  rw [hd,mul_div_cancel_left₀ _ (by positivity)]
  apply mixed_polynomial_bound hr _ _ _ (by positivity) htrace
  · exact fun i h => by exact_mod_cast hpos i h
  · exact fun i h => by exact_mod_cast hlc i h

end
end Bogomolov
