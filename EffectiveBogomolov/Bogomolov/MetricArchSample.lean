import Bogomolov.MetricRealMass
import Bogomolov.GeoTanArchSample

/-! Canonical samples in the same Euclidean space at each number-field
place. Their measure, tangent planes, complex structure and kernel are
fixed by the original projective presentation. -/

open NumberField Set Module MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S) (v : InfinitePlace K)

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] in
theorem archEuclidean_rank (P : A → I → F) :
    finrank ℝ (archEuclidean P) = 2*ambientDim P := by simp [archEuclidean]

theorem ProjectiveMetricModel.archAxes_hermitian :
    GeoHermitian (archFiberModel H v).toKummerPresentation (D.archAxes H v) := by
  intro x
  rw [← D.rotation_apply H v x,LinearIsometryEquiv.norm_map]

def ProjectiveMetricModel.sample :
    TorusSample (archEuclidean P) (archEuclidean P) (Fin (2*ambientDim P)) (Fin (2*dimension P S)) :=
  (geoExtension (archFiberEmbedding v)).archSample H (D.archAxes H v)
    (D.archAxes_hermitian H v) hs

theorem ProjectiveMetricModel.sample_periods :
    (D.sample H hs v).periods = geoPeriods (archFiberModel H v) (D.archAxes H v) :=
  (geoExtension (archFiberEmbedding v)).archSample_periods H _ (D.archAxes_hermitian H v) hs

theorem ProjectiveMetricModel.sample_complex :
    (D.sample H hs v).complexPlanes (D.rotation H v) := by
  apply (geoExtension (archFiberEmbedding v)).archSample_complex H _
    (D.archAxes_hermitian H v) hs
  intro x
  exact (congrArg (D.rotation H v) ((D.archAxes H v).apply_symm_apply x).symm).trans
    (D.rotation_apply H v _)

theorem ProjectiveMetricModel.sample_prob :
    (D.sample H hs v).ρ = geoProb (archFiberModel H v) (D.archAxes H v)
      ((geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S) :=
  (geoExtension (archFiberEmbedding v)).archSample_prob H _ (D.archAxes_hermitian H v) hs

theorem ProjectiveMetricModel.sample_id :
    ∀ᵐ x ∂(D.sample H hs v).ρ, (D.sample H hs v).p x = x :=
  geoSampleAt_id _ _ _ _ _ _

theorem ProjectiveMetricModel.sample_plane :
    ∀ᵐ x ∂(D.sample H hs v).ρ,
      (D.sample H hs v).plane x = geoLiftPlane (archFiberModel H v) (D.archAxes H v)
        ((geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S) x :=
  geoSampleAt_plane _ _ _ _ _ _

theorem ProjectiveMetricModel.sample_diagonal :
    let M := D.sample H hs v
    MeanDiagonal M.b M.ρ M.T (M.frequencies (archEuclidean_rank P)) :=
  (geoExtension (archFiberEmbedding v)).archSample_diagonal H _ (D.archAxes_hermitian H v)
    hs (archEuclidean_rank P)

theorem ProjectiveMetricModel.sample_positive (ht : transverse P S)
    (i : Fin (2*ambientDim P)) :
    0 < (D.sample H hs v).frequencies (archEuclidean_rank P) i :=
  (geoExtension (archFiberEmbedding v)).archSample_positive H _ (D.archAxes_hermitian H v)
    hs ht (archEuclidean_rank P) i

def ProjectiveMetricModel.sampleLift (Y : candidates P S) :
    CycleLift (D.sample H hs v) (ambientDim P) (dimension P Y.val)
      ((geoExtension (archFiberEmbedding v)).archMass H (D.archAxes H v) univ)
      ((geoExtension (archFiberEmbedding v)).archMass H (D.archAxes H v) Y.val) :=
  (geoExtension (archFiberEmbedding v)).archCycleLift H _ (D.archAxes_hermitian H v) hs Y

theorem ProjectiveMetricModel.sample_diagonal_of_charpoly (w : InfinitePlace K)
    (h : (D.sample H hs v).mean.charpoly = (D.sample H hs w).mean.charpoly) :
    let M := D.sample H hs v
    MeanDiagonal M.b M.ρ M.T ((D.sample H hs w).frequencies (archEuclidean_rank P)) := by
  rw [← (D.sample H hs v).frequencies_eq _ (D.sample H hs w) h]
  exact D.sample_diagonal H hs v

end
end Bogomolov
