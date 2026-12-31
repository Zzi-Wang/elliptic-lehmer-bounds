import Bogomolov.ArithCanonicalLimit

/-! Additivity of the normalized projective heights on arbitrary
external products and the unnormalized projection formula. -/
namespace Bogomolov
open Filter Topology Set Module
noncomputable section

variable {I J F A B : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype J] {P : A → I → F} {Q : B → J → F} {S : Set A} {T : Set B}

theorem hilbertMean_outer_sharp [Nonempty A] [Nonempty B]
    (hp : ∀ x, P x ≠ 0) (hq : ∀ y, Q y ≠ 0) {n : ℕ} (hn : 0 < n) :
    hilbertMean (outerFamily P Q) n ≤ hilbertMean P n + hilbertMean Q n +
      Real.log (powerRank (outerFamily P Q) n) / n := by
  have hV := evaluation_rank_pos hp n
  have hW := evaluation_rank_pos hq n
  let N := finrank F (evaluationSpace (outerFamily P Q) n)
  have hF := log_factorial_bound (h := N) (N := N) (n := 1) (by rw [pow_one])
  unfold N at hF
  rw [evaluation_rank_outer] at hF
  have hi := (segre_grass_bounds hp hq n).2.trans (add_le_add le_rfl hF)
  rw [Nat.cast_mul,Nat.cast_one,mul_one] at hi
  rw [show powerRank (outerFamily P Q) n = N from rfl]
  unfold N hilbertMean
  rw [evaluation_rank_outer,Nat.cast_mul]
  field_simp
  linarith

variable [IsAlgClosed F]

theorem outer_hilbert_limit (hp : ∀ x, P x ≠ 0) (hq : ∀ y, Q y ≠ 0)
    (hi : @IsIrreducible A (zariski P) univ) (hj : @IsIrreducible B (zariski Q) univ) :
    Tendsto (hilbertMean (outerFamily P Q)) atTop (𝓝 (projectiveMean P + projectiveMean Q)) := by
  have : Nonempty A := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have : Nonempty B := Set.nonempty_iff_univ_nonempty.mpr hj.1
  have h₁ := (hilbertMean_tendsto hp hi).add (hilbertMean_tendsto hq hj)
  have h₂ := h₁.add (arith_log_rank_tendsto (P := outerFamily P Q)
    (fun z => outerVector_ne (hp z.1) (hq z.2)))
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    ((eventually_gt_atTop 0).mono fun _ hn => (hilbertMean_outer hp hq hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn => hilbertMean_outer_sharp hp hq hn)

theorem projectiveMean_outer (hp : ∀ x, P x ≠ 0) (hq : ∀ y, Q y ≠ 0)
    (hi : @IsIrreducible A (zariski P) univ) (hj : @IsIrreducible B (zariski Q) univ) :
    projectiveMean (outerFamily P Q) = projectiveMean P + projectiveMean Q :=
  (outer_hilbert_limit hp hq hi hj).limsup_eq

variable [AddCommGroup A] [AddCommGroup B]

theorem KummerPresentation.arithmeticMean_outer (H : KummerPresentation P)
    (G : KummerPresentation Q) (hs : @IsIrreducible A (zariski P) S)
    (ht : @IsIrreducible B (zariski Q) T) (k : ℕ) :
    Tendsto (arithmeticMeanSeq (outerFamily P Q) (S ×ˢ T) k) atTop
      (𝓝 ((1/4:ℝ)^k * (projectiveMean (doubledCoords P S k) +
        projectiveMean (doubledCoords Q T k)))) := by
  have h := outer_hilbert_limit (fun _ => H.nonzero _) (fun _ => G.nonzero _)
    (H.doubled_integral hs k) (G.doubled_integral ht k)
  apply (h.const_mul ((1/4:ℝ)^k)).congr'
  refine Eventually.of_forall fun n => ?_
  have he : doubledCoords (outerFamily P Q) (S ×ˢ T) k =
      outerFamily (doubledCoords P S k) (doubledCoords Q T k) ∘ Equiv.Set.prod S T := rfl
  rw [arithmeticMeanSeq,he,hilbertMean_surjective _ (Equiv.Set.prod S T).surjective]
  rfl

theorem KummerPresentation.upperHilbert_outer (H : KummerPresentation P)
    (G : KummerPresentation Q) (hs : @IsIrreducible A (zariski P) S)
    (ht : @IsIrreducible B (zariski Q) T) :
    upperHilbertMean (outerFamily P Q) (S ×ˢ T) =
      upperHilbertMean P S + upperHilbertMean Q T := by
  have h := (H.upperHilbert_limit hs).add (G.upperHilbert_limit ht)
  unfold upperHilbertMean
  simp_rw [fun k => (H.arithmeticMean_outer G hs ht k).limsup_eq,mul_add]
  exact h.limsup_eq

theorem KummerPresentation.outer_intersection (H : KummerPresentation P)
    (G : KummerPresentation Q) (hs : @IsIrreducible A (zariski P) S)
    (ht : @IsIrreducible B (zariski Q) T) :
    upperHilbertIntersection (outerFamily P Q) (S ×ˢ T) =
      ((dimension P S + dimension Q T + 1).choose (dimension Q T):ℝ) *
        projectiveDegree Q T * upperHilbertIntersection P S +
      ((dimension P S + dimension Q T + 1).choose (dimension P S):ℝ) *
        projectiveDegree P S * upperHilbertIntersection Q T := by
  obtain ⟨hd,hD⟩ := projective_outer H.nonzero G.nonzero hs.1 ht.1
  have h₁ := Nat.choose_mul_succ_eq (dimension P S + dimension Q T) (dimension Q T)
  have h₂ := Nat.choose_mul_succ_eq (dimension P S + dimension Q T) (dimension P S)
  rw [show dimension P S + dimension Q T + 1 - dimension Q T = dimension P S + 1 by omega,
    ← Nat.choose_symm_add] at h₁
  rw [show dimension P S + dimension Q T + 1 - dimension P S = dimension Q T + 1 by omega] at h₂
  have e₁ := congrArg Nat.cast (α := ℕ) (β := ℝ) h₁
  have e₂ := congrArg Nat.cast (α := ℕ) (β := ℝ) h₂
  unfold upperHilbertIntersection
  rw [hd,hD,H.upperHilbert_outer G hs ht]
  push_cast at e₁ e₂ ⊢
  linear_combination (projectiveDegree P S * (projectiveDegree Q T:ℝ) * upperHilbertMean P S) * e₁ +
    (projectiveDegree P S * (projectiveDegree Q T:ℝ) * upperHilbertMean Q T) * e₂

end
end Bogomolov
