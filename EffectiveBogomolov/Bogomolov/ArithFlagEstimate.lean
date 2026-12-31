import Bogomolov.ArithBiAxis

/-! A direct effective bound for arithmetic heights on flags, using
only point heights and the geometric first mixed degree upstairs. -/
namespace Bogomolov
open Set
noncomputable section

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : Y → I → F} {Q : Y → J → F} {S T : Set Y}
    {e a b r k m : ℕ} {c H K : ℝ} {D : Set S}

theorem SparseFlag.axis_dense_bound (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = r+k) (ht : dimension P T = r) (ha : 0 < a) (hb : 0 < b)
    (hd : @Dense S (subZariski Q S) D)
    (hD : ∀ x ∈ D, absHeight (P x) ≤ H ∧ absHeight (Q x) ≤ K) :
    ((r+k+1).choose k:ℝ) * b^k * ((a:ℝ)^(r+1) * locusVolume P T) ≤
      m * ((((r+k:ℕ):ℝ)+1) * projectiveDegree (scaledDiagonal P Q a b) S *
        (a*H + b*(K+c))) := by
  have hi := hl.flag.start_integral
  have h₀ := (scaledDiagonal_locus_dimension h hp hq hi ha hb).trans hr
  have h₁ : RegularSeries Q (scaledDiagonal P Q a b) (e*a+1*b) :=
    (h.power _).diagonal ((RegularSeries.refl Q).power _)
  have h₂ : ∀ x ∈ D, absHeight (scaledDiagonal P Q a b x) ≤ a*H+b*K := by
    intro x hx
    rw [scaledDiagonal_height hp hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hD x hx).1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hD x hx).2 (Nat.cast_nonneg _))
  have h₃ := h₁.locusVolume_dense (scaledDiagonal_nonzero hp hq a b) hi hd h₂
  rw [h₀] at h₃
  apply (hl.axis_bound h hp hq hc hr ht ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (add_le_add h₃ le_rfl).trans_eq (by ring)

theorem SparseFlag.trace_bound (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = r+k) (ht : dimension P T = r) (ha : 0 < a) (hb : 0 < b)
    (hd : @Dense S (subZariski Q S) D)
    (hD : ∀ x ∈ D, absHeight (P x) ≤ H ∧ absHeight (Q x) ≤ K) :
    ((r+k+1).choose k:ℝ) * b^k * ((a:ℝ)^(r+1) * locusVolume P T) ≤
      m * ((((r+k:ℕ):ℝ)+1) *
        (((a:ℝ)*firstDegree P Q S/projectiveDegree Q S + b)^(r+k)*projectiveDegree Q S) *
        (a*H + b*(K+c))) := by
  have : Nonempty S := hl.flag.start_integral.1.to_subtype
  obtain ⟨x,hx⟩ := @Dense.nonempty S (subZariski Q S) D _ hd
  have hH := (absHeight_nonneg _).trans (hD x hx).1
  have hK := (absHeight_nonneg _).trans (hD x hx).2
  have hc' := hl.cost_nonneg
  have h₁ := h.scaled_degree hp hq hl.flag.start_integral ha hb
  rw [hr] at h₁
  apply (hl.axis_dense_bound h hp hq hc hr ht ha hb hd hD).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)) (by positivity)

end
end Bogomolov
