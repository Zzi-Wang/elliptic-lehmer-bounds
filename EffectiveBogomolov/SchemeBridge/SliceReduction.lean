import SchemeBridge.SpectralMoment
import SchemeBridge.ArithmeticReduction
import Bogomolov.ActionField

/-! For each ordered spectral pair it suffices to select two successive
sets of low-cost cuts approximating the actual moment on the initial
variety, uniformly over all embeddings. -/
open Bogomolov Set NumberField Module MeasureTheory Filter Topology
noncomputable section
namespace SchemeBridge

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ} [NumberField K] [IsTotallyComplex K]
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S) (w : InfinitePlace K)
    (h : ActionField H K) {r : ℕ}

include h in
theorem covariance_from_slices (hr : dimension P S = 1+r)
    (ht : transverse P S) {μ : ℝ} (hμ : μ ∈ thresholds P 1 S)
    (hcut : ∀ i j, meanSpectrum D H hs w i ≤ meanSpectrum D H hs w j →
      ∀ (R : SpectralPair D H hs w i j)
      (f : InfinitePlace K → archEuclidean P → ℝ),
      (∀ v, Trig (D.sample H hs v).periods (f v)) →
      ∀ t : ℝ, ∀ n, ∀ ε > 0, ∀ᶠ k in atTop, R.lineSlices h true
        (fun v => metricSquareWeight (f v) (f v)) t (R.localMoment f t n) r n k ε) :
    PlaceCovariance (D.sample H hs) archWeight (meanSpectrum D H hs w)
      (ambientDim P) (dimension P S) μ := by
  have hD : 0 < (projectiveDegree P S:ℝ) :=
    Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
  have hr' : 1 ≤ (dimension P S:ℝ) := by rw [hr]; norm_num
  have hn : (Fintype.card (Fin (2*ambientDim P)):ℝ) = 2 * (ambientDim P:ℝ) := by simp
  apply moment_covariance (D.sample H hs) archWeight (fun v => (archWeight_pos v).le)
    (archWeight_sum K) hD hr' hn (D.sample_positive H hs w ht) (common_diagonal D H hs w)
  intro i j hij f hf h₀ A₀ hb t
  obtain ⟨R⟩ := spectral_pair_exists D H hs w i j ht
  exact R.moment_bound f hf h₀ h hr ht hij hμ hb t (hcut i j hij R f hf t)

end SchemeBridge
end
