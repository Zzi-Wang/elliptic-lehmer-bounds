import SchemeBridge.MetricCycle
import Bogomolov.MetricArchSample
import Bogomolov.MetricTwist

/-! The periodic lifts in the heat argument are supplied by actual
cycles. Their two mass parameters are the algebraic degrees. -/
open Bogomolov NumberField Set
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I]
    [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : A → I → F} {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

def archimedeanLift (Y : candidates P S) (v : InfinitePlace K) :
    CycleLift (D.sample H hs v) (ambientDim P) (dimension P Y.val)
      (geomDegree P 1 univ) (geomDegree P 1 Y.val) := by
  have h := D.sampleLift H hs v Y
  rw [metric_arch_cycle_degree H D v H.integral,
    metric_arch_cycle_degree H D v Y.prop.2.integral] at h
  simpa only [geomDegree,Nat.cast_one,one_pow,div_one] using h

variable [NumberField K]

theorem archimedean_bound (ht : transverse P S)
    (w : InfinitePlace K)
    (he : ∀ v, (D.sample H hs v).mean.charpoly = (D.sample H hs w).mean.charpoly)
    (hc : PlaceCovariance (D.sample H hs) archWeight
      ((D.sample H hs w).frequencies (archEuclidean_rank P))
      (ambientDim P) (dimension P S) (minimumHeight P 1 S))
    {b : ℕ} (hb : 0 < b) :
    ObstructionBound P b S ∧ DegreeBound P b S := by
  have hE : Nontrivial (archEuclidean P) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by
      rw [archEuclidean_rank P]
      exact Nat.mul_pos (by decide) (Nat.zero_lt_of_lt (H.dim_lt hs)))
  exact projective_reduction (D.sample H hs) archWeight H hs
    (fun v => (archWeight_pos v).le) (archWeight_sum K) (D.sample_positive H hs w ht)
    (fun v => D.sample_diagonal_of_charpoly H hs v w (he v))
    (archEuclidean_rank P) (archimedeanLift D H hs) hc hb

end SchemeBridge
end

