import Bogomolov.ArithSampleSquare
import Bogomolov.ArithCurvePower

/-! Normalization of the mixed arithmetic volume for repeated samples. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {X A I F : Type*} [Field F] [Fintype I] [AddCommGroup A]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {u : X → A}

theorem sampleVolume_diagonal (H : KummerPresentation P) (hu : CurveSeries (P ∘ u)) :
    sampleVolume (segreProduct P P) (fun x => (u x,u x)) = 4 * sampleVolume P u := by
  let w := fun x => (u x,u x)
  let R := segreProduct P P
  have hw : CurveSeries (R ∘ w) := hu.diagonal (fun _ => H.nonzero _)
  let J := H.productModel H
  have h₁ := J.sample_volume_limit hw
  have h₂ := (H.sample_volume_limit hu).const_mul 4
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards with k
  have he := (J.sample_series hw k).1.volume_reindex (curveSwap I I)
    (sampleGraph_swap P P u u k) (J.sample_nonzero w k)
  have hd := curveVolume_diagonal (H.sample_series hu k).1 (H.sample_nonzero u k)
  rw [mul_left_comm,← hd,he]

theorem sampleMixed_diagonal (H : KummerPresentation P) (hu : CurveSeries (P ∘ u)) :
    sampleMixed P P u u = sampleVolume P u := by
  rw [sampleMixed,sampleVolume_diagonal H hu]
  ring

omit [Fintype I] [AddCommGroup A] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem arith_restrict_curve {S : Set A} (hS : IntegralProper P S) (hd : dimension P S = 1) :
    CurveSeries (P ∘ (fun x : S => x.val)) := by
  refine ⟨arith_restrict_integral hS.integral,?_⟩
  change dimension (fun x : S => P x.val) univ = _
  rw [dimension,arith_restrict_hilbert]
  exact hd

theorem sampleMixed_restrict (H : PolarizedModel P) {S : Set A}
    (hS : IntegralProper P S) (hd : dimension P S = 1) :
    sampleMixed P P (fun x : S => x.val) (fun x : S => x.val) = canonicalCurveVolume P S := by
  rw [sampleMixed_diagonal H.toKummerPresentation (arith_restrict_curve hS hd),
    sampleVolume,canonicalCurveVolume]
  change 2 * (projectiveDegree (fun x : S => P x.val) univ:ℝ) * canonicalCurveSlope P S = _
  rw [projectiveDegree,arith_restrict_hilbert]
  rfl

end
end Bogomolov
