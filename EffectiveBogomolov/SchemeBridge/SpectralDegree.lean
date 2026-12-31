import SchemeBridge.SpectralLift
import Bogomolov.GramTrace

/-! The approximating classes have precisely the mixed degree required
in the covariance calculation. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

open Filter Topology

variable {D H hs} {w : InfinitePlace K} {i : Fin (2*ambientDim P)}
    (R : SpectralLift D H hs w i)

theorem SpectralLift.degree_limit (hr : 0 < dimension P S) :
    Tendsto (fun k => (firstDegree (P ∘ (R.op k).val) P S:ℝ) / (R.scale k:ℝ)^2)
      atTop (𝓝 (bandDegree (meanSpectrum D H hs w) (projectiveDegree P S)
        (dimension P S) i)) := by
  refine band_trace_limit (D.sample H hs w).b (meanSpectrum D H hs w)
    (projectiveDegree P S) (Nat.cast_pos.mpr hr)
    (T := fun k => D.realRepresentation H w (R.op k)) (common_frame D H hs w w)
    (fun k => Nat.cast_pos.mpr (R.positive k))
    (fun k j => R.value k (meanSpectrum D H hs w j)) (fun k => R.action k w)
    R.tendsto (fun k => metric_weighted_trace D H hs w (R.op k))

theorem SpectralLift.degree_eventually_positive (hr : 0 < dimension P S)
    (ht : transverse P S) :
    ∀ᶠ k in atTop, 0 < firstDegree (P ∘ (R.op k).val) P S := by
  have hd : 0 < (projectiveDegree P S : ℝ) :=
    Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
  have hl := R.degree_limit hr
  have hp := bandDegree_pos (meanSpectrum D H hs w) _ _
    (D.sample_positive H hs w ht) (Nat.cast_pos.mpr hr) hd i
  filter_upwards [hl.eventually (lt_mem_nhds hp)] with k hk
  rw [div_pos_iff_of_pos_right (sq_pos_of_pos (Nat.cast_pos.mpr (R.positive k)))] at hk
  exact Int.cast_pos.mp hk

end SchemeBridge
end

