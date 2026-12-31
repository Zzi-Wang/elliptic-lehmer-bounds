import SchemeBridge.SpectralPair
import SchemeBridge.ArithMean
import Bogomolov.ArithSliceLimit

/-! The integral spectral pair controls both errors in the
weighted arithmetic index estimate. -/
open Bogomolov NumberField Set Module Filter Topology
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    {D : ProjectiveMetricModel P K m} {H : PolarizedModel P}
    {S : Set A} {hs : IntegralProper P S} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j)

theorem normalizedCorrection_eq (ht : transverse P S) :
    normalizedCorrection D H hs w i j = (meanSpectrum D H hs w i)⁻¹ *
      shift (meanSpectrum D H hs w) (dimension P S) i j := by
  have hi : 0 < meanSpectrum D H hs w i := D.sample_positive H hs w ht _
  unfold normalizedCorrection shift
  split
  · rw [← mul_div_assoc,inv_mul_cancel₀ hi.ne',one_div]
  · rw [mul_zero]

theorem SpectralPair.mass_gaps (hr : 0 < dimension P S) (ht : transverse P S)
    (v : InfinitePlace K) :
    Tendsto (fun n => D.relativeGap H hs v (R.left.op n) (R.right.op n) (R.weights n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => D.degreeError H hs v (R.left.op n) (R.right.op n) (R.weights n)
      ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)) atTop (𝓝 0) := by
  have hw := R.limits
  rw [normalizedCorrection_eq ht] at hw
  have hq : ∀ k, 0 < meanSpectrum D H hs w k := D.sample_positive H hs w ht
  exact D.spectral_gaps H hs v hq hr (common_frame D H hs w v)
    (fun n => Nat.cast_pos.mpr (R.left.positive n))
    (fun n => Nat.cast_pos.mpr (R.right.positive n))
    (f := fun n k => R.left.value n (meanSpectrum D H hs w k))
    (g := fun n k => R.right.value n (meanSpectrum D H hs w k))
    (fun n => R.left.action n v) (fun n => R.right.action n v)
    R.left.tendsto R.right.tendsto hw

def SpectralPair.weightedConstant (v : InfinitePlace K) (t a : ℝ) (n : ℕ) :=
  D.weightedIndexLeading H hs v (R.left.op n) (R.right.op n) (R.weights n) (dimension P S)
    ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2) t a

theorem SpectralPair.weighted_bound (hr : 0 < dimension P S) (ht : transverse P S)
    (hij : meanSpectrum D H hs w i ≤ meanSpectrum D H hs w j)
    {t : ℝ} (h : t ∈ thresholds P 1 S) :
    ∃ M : ℝ, M ≤ 432*(ambientDim P:ℝ)^4 * meanSpectrum D H hs w i *
        meanSpectrum D H hs w j * (projectiveDegree P S:ℝ)^2*t ∧
      ∀ (v : InfinitePlace K) (a : ℝ), Tendsto (R.weightedConstant v t a) atTop (𝓝 M) := by
  obtain ⟨M,hM,hl⟩ := R.constant_bound hr ht hij h
  refine ⟨M,hM,fun v a => ?_⟩
  obtain ⟨h₀,h₁⟩ := R.mass_gaps hr ht v
  exact arith_index_leading_limit (D := projectiveDegree P S) (a := a) hl h₀ h₁

theorem SpectralPair.weighted_limit (hr : 0 < dimension P S) (ht : transverse P S)
    (hij : meanSpectrum D H hs w i ≤ meanSpectrum D H hs w j)
    {t : ℝ} (h : t ∈ thresholds P 1 S) {f : ℕ → ℝ} {L a : ℝ} {v : InfinitePlace K}
    (hl : Tendsto f atTop (𝓝 L))
    (hf : ∀ᶠ n in atTop, f n ≤ R.weightedConstant v t a n) :
    L ≤ 432*(ambientDim P:ℝ)^4 * meanSpectrum D H hs w i *
      meanSpectrum D H hs w j * (projectiveDegree P S:ℝ)^2*t := by
  obtain ⟨_,h₀,h₁⟩ := R.weighted_bound hr ht hij h
  exact (le_of_tendsto_of_tendsto hl (h₁ v a) hf).trans h₀


theorem arith_surface_transfer {r k l : ℕ} {T : Set A}
    (ht : IntegralProper P T) (hr : dimension P S = 1+r)
    (hf : ProjectiveFlag (orbitPair P k) S T r l)
    (w : InfinitePlace K) (u v : geoEndRing H) (W : SquareWeights) (σ : Bool)
    (h : SurfaceGramDegrees (squareLeft H u W σ k) (squareRight H u W k)
      (squareCutFamily H v W σ k) (T ×ˢ T) W σ (graphScale k * projectiveDegree P T)
      (D.sampleMean H ht w) (polarizationGram (D.realRepresentation H w u))
      (polarizationGram (D.realRepresentation H w v))) :
    D.surfaceDegrees H hs w u v W σ k T := by
  unfold ProjectiveMetricModel.surfaceDegrees
  rw [D.unitMean_eq H hs w ht (by omega) (orbit_flag_mean D H hs ht hf hr w)]
  exact h

theorem SpectralPair.slice_limit {r n : ℕ} (hr : dimension P S = 1+r)
    {t a L : ℝ} (h : t ∈ thresholds P 1 S)
    {σ : Bool} {v : InfinitePlace K} {T : ℕ → Set A} {U : ℕ → Set (A × A)}
    {l l' N : ℕ → ℕ} {c c' δ target : ℕ → ℝ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0))
    (hδ : Tendsto (fun k => N k * δ k / graphScale k) atTop (𝓝 0))
    (hf : ∀ᶠ k in atTop, SparseFlag (orbitPair P k) S (T k) r (l k) (c k))
    (hl : ∀ᶠ k in atTop, SparseFlag (squareBase H (R.right.op n) (R.weights n) σ k)
      (T k ×ˢ T k) (U k) 1 (l' k) (c' k))
    (hg : ∀ᶠ k in atTop, D.surfaceDegrees H hs v (R.left.op n) (R.right.op n)
      (R.weights n) σ k (T k))
    (hn : ∀ᶠ k in atTop, 0 < N k) (hδ' : ∀ᶠ k in atTop, 0 ≤ δ k)
    (htest : ∀ᶠ k in atTop, (squareLeft H (R.left.op n) (R.weights n) σ k).LineTests
      (squareRight H (R.left.op n) (R.weights n) k) (U k) (N k) (target k) (δ k)
        (arithTwistScale (R.weights n) k ((R.left.scale n:ℝ)^2)*a))
    (hL : Tendsto (fun k => target k / arithIndexScale (R.weights n) (1+r) k (l k) (l' k)
      ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)) atTop (𝓝 L)) :
    L ≤ R.weightedConstant v t a n :=
  D.square_slice_limit H hs v (R.left.op n) (R.right.op n) (R.weights n) hr h
    (pow_pos (Nat.cast_pos.mpr (R.left.positive n)) 2)
    (pow_pos (Nat.cast_pos.mpr (R.right.positive n)) 2)
    (R.left.dominated n) (R.right.dominated n) hc hc' hδ hf hl hg hn hδ' htest hL

end SchemeBridge
end

