import SchemeBridge.ArchimedeanLift
import SchemeBridge.MetricTrace
import Bogomolov.GeoTanRationalMean

/-! The mean tangent projection is realized by one rational algebraic
endomorphism at all archimedean places. Consequently its characteristic
polynomial and the ordered real eigenvalues are independent of place. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

open MeasureTheory
open scoped RealInnerProductSpace

theorem diagonal_eigenvectors {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (M : TorusSample E X ι κ)
    {q : ι → ℝ} (h : MeanDiagonal M.b M.ρ M.T q) (j : ι) :
    M.mean (M.b j) = q j • M.b j := by
  apply M.b.repr.injective
  ext i
  rw [M.b.repr_apply_apply,M.b.repr_apply_apply,M.mean_inner,real_inner_smul_right,
    orthonormal_iff_ite.mp M.b.orthonormal]
  change (∫ x, projection M.b M.T i j x ∂M.ρ) = _
  rw [h]
  split <;> simp_all

theorem common_algebraic_mean (w : InfinitePlace K) :
    ∃ (n : ℕ) (u : geoEndRing H), 0 < n ∧
      ∀ v, D.realRepresentation H v u = (n:ℝ) • D.sampleMean H hs v :=
  D.mean_transport H hs (metric_ambient_invariant D H) (metric_weighted_invariant D H hs)
    (D.sample_mean_periods H hs) w

theorem common_charpoly (v w : InfinitePlace K) :
    (D.sample H hs v).mean.charpoly = (D.sample H hs w).mean.charpoly :=
  D.mean_charpoly H hs (metric_ambient_invariant D H) (metric_weighted_invariant D H hs)
    (D.sample_mean_periods H hs) v w

def meanSpectrum (w : InfinitePlace K) : Fin (2*ambientDim P) → ℝ :=
  (D.sample H hs w).frequencies (archEuclidean_rank P)

theorem common_spectrum (v w : InfinitePlace K) :
    meanSpectrum D H hs v = meanSpectrum D H hs w :=
  (D.sample H hs v).frequencies_eq _ (D.sample H hs w) (common_charpoly D H hs v w)

theorem common_diagonal (w v : InfinitePlace K) :
    MeanDiagonal (D.sample H hs v).b (D.sample H hs v).ρ (D.sample H hs v).T
      (meanSpectrum D H hs w) :=
  D.sample_diagonal_of_charpoly H hs v w (common_charpoly D H hs v w)

theorem common_frame (w v : InfinitePlace K) (i : Fin (2*ambientDim P)) :
    D.sampleMean H hs v ((D.sample H hs v).b i) =
      meanSpectrum D H hs w i • (D.sample H hs v).b i :=
  diagonal_eigenvectors (D.sample H hs v) (common_diagonal D H hs w v) i

variable [NumberField K]

theorem bound_of_covariance (ht : transverse P S) (w : InfinitePlace K)
    (hc : PlaceCovariance (D.sample H hs) archWeight (meanSpectrum D H hs w)
      (ambientDim P) (dimension P S) (minimumHeight P 1 S))
    {b : ℕ} (hb : 0 < b) : ObstructionBound P b S ∧ DegreeBound P b S :=
  archimedean_bound D H hs ht w (fun v => common_charpoly D H hs v w) hc hb

end SchemeBridge
end

