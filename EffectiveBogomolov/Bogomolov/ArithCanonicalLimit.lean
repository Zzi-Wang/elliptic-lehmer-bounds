import Bogomolov.ArithProjectionLimit
import Bogomolov.ArithGraphLimit

/-! The iterated limsups in the arithmetic self-intersection are
ordinary limits in every dimension. The finite doubling map need
not be generically one-to-one on the locus. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {X A I F : Type*} [Field F] [Fintype I] [AddCommGroup A]
    {P : A → I → F} {S : Set A} {m : ℕ} {L : QuarticLift I F m}

theorem QuarticLift.projective_orbit (h : L.represents P) (S : Set A) (k : ℕ) :
    equalProjective (L.orbitSeries (fun x : S => P x) k) (doubledCoords P S k) :=
  fun x => L.orbit h x.val k

theorem KummerPresentation.doubled_integral [IsAlgClosed F] (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    @IsIrreducible S (zariski (doubledCoords P S k)) univ := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  rw [← (QuarticLift.projective_orbit hL S k).topology]
  exact series_irreducible (L.orbit_le _ k) (arith_restrict_integral hi)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem equalProjective.hilbertMean_eq {Q R : X → I → F} (h : equalProjective Q R) :
    hilbertMean Q = hilbertMean R := by
  funext n
  have he : evaluationSpace Q n = evaluationSpace R n := (h.power n).span
  rw [hilbertMean,hilbertMean,he]

theorem equalProjective.mean {Q R : X → I → F} (h : equalProjective Q R) :
    projectiveMean Q = projectiveMean R := congrArg (fun u => limsup u atTop) h.hilbertMean_eq

variable [IsAlgClosed F]

theorem QuarticLift.step_mean {Q : X → I → F} (L : QuarticLift I F m)
    (hv : ∀ x, L.valid (Q x)) (hi : @IsIrreducible X (zariski Q) univ) :
    projectiveMean (L.step ∘ Q) ≤ 4*projectiveMean Q +
      (absHeight L.coeff + Real.log (Fintype.card (Fin 4 → I))) := by
  have he : ProjectiveExpansion (L.step ∘ Q) (seriesPower Q 4) L.coeff
      (fun _ t => t) := fun _ _ => rfl
  have hle := he.series_le
  rw [linearSeries_pow] at hle
  have h := he.mean_bound (by decide) (fun x => (L.valid_step (hv x)).1)
    (fun x => (hv x).1) (series_irreducible hle hi) hi
    (L.series_saturated (fun x => (hv x).2 0))
  simpa only [Nat.cast_ofNat] using h

theorem KummerPresentation.arithmeticMean_limit (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    Tendsto (arithmeticMeanSeq P S k) atTop
      (𝓝 ((1/4:ℝ)^k * projectiveMean (doubledCoords P S k))) :=
  (hilbertMean_tendsto (fun _ => H.nonzero _) (H.doubled_integral hi k)).const_mul _

theorem KummerPresentation.upperHilbert_limit (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) :
    Tendsto (fun k => (1/4:ℝ)^k * projectiveMean (doubledCoords P S k)) atTop
      (𝓝 (upperHilbertMean P S)) := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  unfold upperHilbertMean
  simp_rw [fun k => (H.arithmeticMean_limit hi k).limsup_eq]
  apply arith_one_sided (C := absHeight L.coeff + Real.log (Fintype.card (Fin 4 → I)))
    (fun k => projectiveMean_nonneg (fun _ => H.nonzero _) (H.doubled_integral hi k))
    (add_nonneg (absHeight_nonneg _) (Real.log_natCast_nonneg _))
  intro k
  have he : equalProjective (L.step ∘ doubledCoords P S k) (doubledCoords P S (k+1)) := by
    intro x
    unfold Function.comp doubledCoords
    rw [pow_succ' (2:ℕ) k,mul_smul]
    exact hL.2.2 _
  exact le_trans he.mean.symm.le <| L.step_mean (fun _ => L.valid_of_represents hL _) (H.doubled_integral hi k)

theorem KummerPresentation.upperHilbert_nonneg (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) : 0 ≤ upperHilbertMean P S :=
  ge_of_tendsto (H.upperHilbert_limit hi) (Eventually.of_forall fun k =>
    mul_nonneg (by positivity)
      (projectiveMean_nonneg (fun _ => H.nonzero _) (H.doubled_integral hi k)))

end
end Bogomolov
