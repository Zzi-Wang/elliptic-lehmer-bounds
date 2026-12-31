import Bogomolov.ArithRestrictionDegree

/-! The first mixed coefficient is unchanged under restriction along
an integral flag, after division by the product of the cut degrees. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F} {e k m r : ℕ} {S T : Set Y}

def firstDegree (P : Y → I → F) (Q : Y → J → F) (S : Set Y) : ℤ :=
  projectiveMixed (arith_slice P S) (arith_slice Q S) 1

omit [Fintype I] [Fintype J] in
theorem slice_dimension (Q : Y → J → F) (S : Set Y) :
    dimension (arith_slice Q S) univ = dimension Q S :=
  congrArg dimOf (arith_restrict_hilbert Q S)

omit [Fintype I] [Fintype J] in
theorem slice_degree (Q : Y → J → F) (S : Set Y) :
    projectiveDegree (arith_slice Q S) univ = projectiveDegree Q S :=
  congrArg degreeOf (arith_restrict_hilbert Q S)

theorem arith_cut_first_le (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) S) (hi' : @IsIrreducible Y (zariski Q) T)
    (ht : T ⊆ S) (hd : dimension Q S = r+1+1)
    {d : ℕ} {f : MvPolynomial J F} (hf : f.IsHomogeneous d) (hd' : 0 < d)
    {x : Y} (hx : x ∈ S) (he : eval (Q x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal Q S ⊔ Ideal.span {f}) (locusIdeal Q T)) :
    firstDegree P Q T ≤ d * firstDegree P Q S := by
  obtain ⟨hd₁,hD⟩ := arith_hypersurface_degree hq hi hd hd' hf hx he hs
  let u (y : T) : S := ⟨y.val,ht y.prop⟩
  have hs₀ : f ∈ locusIdeal Q T := hs.1 ((le_sup_right :
    Ideal.span {f} ≤ locusIdeal Q S ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _)))
  have h₀ : @IsIrreducible S (zariski (arith_slice Q S)) univ := arith_restrict_integral hi
  have hs' : (fun y : S => eval (Q y) f) ∈ (linearSeries (arith_slice Q S))^d :=
    series_of_homogeneous hf
  have hn : (fun y : S => eval (Q y) f) ≠ 0 := Function.ne_iff.mpr ⟨⟨x,hx⟩,he⟩
  have heq : projectiveDegree (arith_slice Q T) univ =
      d * projectiveDegree (arith_slice Q S) univ := by rw [slice_degree,slice_degree,hD]
  have e₁ : arith_slice P S ∘ u = arith_slice P T := rfl
  have e₂ : arith_slice Q S ∘ u = arith_slice Q T := rfl
  have hreg : RegularSeries (arith_slice Q S) (arith_slice P S) e :=
    h.pull (fun y : S => y.val)
  have hi₁ : @IsIrreducible T (zariski (arith_slice Q T)) univ := arith_restrict_integral hi'
  have hd₂ := (slice_dimension Q T).trans hd₁
  rw [← e₂] at hi₁ hd₂ heq
  unfold firstDegree
  rw [← e₁,← e₂]
  exact projectiveMixed_restriction_le (u := u) hreg
    (fun _ => hp _) (fun _ => hq _) h₀ hi₁ ((slice_dimension Q S).trans hd) hd₂ heq hs' hn
    (fun y => locus_eval Q hs₀ y.prop)

omit [Fintype J] in
theorem ProjectiveFlag.start_integral (h : ProjectiveFlag Q S T k m) :
    @IsIrreducible Y (zariski Q) S := by
  cases h with
  | nil hi => exact hi
  | cut hi _ _ _ _ _ _ _ => exact hi

theorem ProjectiveFlag.first_le (hl : ProjectiveFlag Q S T k m)
    (h : RegularSeries Q P e) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hd : dimension Q S = r+1+k) :
    firstDegree P Q T ≤ m * firstDegree P Q S := by
  induction hl with
  | nil => simp
  | @cut S U T k m d f x hi ht hf₀ hf hx he hs tail ih =>
    have hh : dimension Q S = (r+k)+1+1 := by omega
    have hu := arith_cut_first_le h hp hq hi tail.start_integral ht hh hf hf₀ hx he hs
    have hd₁ := (arith_hypersurface_degree hq hi hh hf₀ hf hx he hs).1
    rw [Nat.cast_mul,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))


theorem firstDegree_complement {Z : Type*} [Fintype Z] {T : Y → Z → F} {f d : ℕ}
    (h : RegularSeries Q P e) (h' : RegularSeries Q T f)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (ht : ∀ x, T x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) S) (hd : dimension Q S = r+1)
    (hs : SeriesSaturated (linearSeries Q) (linearSeries (diagonalSeries P T)) d) :
    firstDegree P Q S + firstDegree T Q S = d * projectiveDegree Q S := by
  let u := fun y : S => y.val
  have h₁ : ∀ x, (P ∘ u) x ≠ 0 := fun _ => hp _
  have h₂ : ∀ x, (Q ∘ u) x ≠ 0 := fun _ => hq _
  have h₃ : ∀ x, (T ∘ u) x ≠ 0 := fun _ => ht _
  have h₄ : @IsIrreducible S (zariski (Q ∘ u)) univ := arith_restrict_integral hi
  have h₅ : dimension (Q ∘ u) univ = r+1 := (slice_dimension Q S).trans hd
  have he : diagonalSeries (P ∘ u) (T ∘ u) = diagonalSeries P T ∘ u := rfl
  have hs' := hs.pull u
  rw [← he] at hs'
  have hsum := ((h.pull u).diagonal (h'.pull u)).mixed_saturated
    (diagonal_nonzero h₁ h₃) h₂ h₄ h₅ hs'
  rw [projectiveMixed_add (h.pull u) (h'.pull u) h₁ h₃ h₂ h₄ h₅ (Nat.succ_pos _)] at hsum
  exact hsum.trans (congrArg ((d:ℤ)*·) (slice_degree Q S))

theorem ProjectiveFlag.first_degree [IsAlgClosed F] (hl : ProjectiveFlag Q S T k m)
    (h : RegularSeries Q P e) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hc : projectivelyClosed Q) (hd : dimension Q S = r+1+k) :
    firstDegree P Q T = m * firstDegree P Q S := by
  obtain ⟨n,Z,hZ,h₁,h₂⟩ := h.saturated_complement hp hq hc
  have hx := hl.first_le h hp hq hd
  have hy := hl.first_le h₁ hZ hq hd
  obtain ⟨hd₁,hD⟩ := hl.degree hq hd
  have ha := firstDegree_complement h h₁ hp hq hZ hl.integral hd₁ h₂
  have hb := firstDegree_complement h h₁ hp hq hZ hl.start_integral
    (show dimension Q S = (r+k)+1 by omega) h₂
  rw [hD] at ha
  exact le_antisymm hx (by linarith [congrArg ((m:ℤ) * ·) hb])

end
end Bogomolov
