import SchemeBridge.SpectralDegree
import Bogomolov.IntegralWeights

/-! Concrete positive integer tests at the two eigenvalues. The shift
is expressed in units of the common scaling of both test directions. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

open Filter Topology
variable (w : InfinitePlace K) (i j : Fin (2*ambientDim P))

def normalizedCorrection :=
  if meanSpectrum D H hs w i = meanSpectrum D H hs w j then
    ((dimension P S:ℝ))⁻¹ else 0

theorem normalizedCorrection_nonneg : 0 ≤ normalizedCorrection D H hs w i j := by
  unfold normalizedCorrection
  split <;> positivity

theorem normalizedCorrection_le :
    (dimension P S:ℝ)*normalizedCorrection D H hs w i j ≤ 1 := by
  unfold normalizedCorrection
  split
  · exact mul_inv_le_one
  · simp

structure SpectralPair where
  left : SpectralLift D H hs w i
  right : SpectralLift D H hs w j
  weights : ℕ → SquareWeights
  size : ℕ → ℝ
  limits : WeightLimits (fun n => (left.scale n:ℝ)^2) (fun n => (right.scale n:ℝ)^2)
    (meanSpectrum D H hs w i)⁻¹ (meanSpectrum D H hs w j)⁻¹
      (normalizedCorrection D H hs w i j) weights size

theorem spectral_pair_exists (ht : transverse P S) :
    Nonempty (SpectralPair D H hs w i j) := by
  let L := spectralLift D H hs w i
  let R := spectralLift D H hs w j
  have hx (n : ℕ) : 0 < (L.scale n)^2 := pow_pos (L.positive n) _
  have hy (n : ℕ) : 0 < (R.scale n)^2 := pow_pos (R.positive n) _
  have ha : 0 < meanSpectrum D H hs w i := D.sample_positive H hs w ht i
  have hb : 0 < meanSpectrum D H hs w j := D.sample_positive H hs w ht j
  have hc := normalizedCorrection_nonneg D H hs w i j
  have hl := integral_weight_limits hx hy (inv_pos.mpr ha).le (inv_pos.mpr hb).le hc
  simp only [Nat.cast_pow] at hl
  exact ⟨⟨L,R,_,_,hl⟩⟩

variable {D H hs w i j} (R : SpectralPair D H hs w i j)

def SpectralPair.constant (t : ℝ) (n : ℕ) :=
  horizontalLeading (dimension P S) (projectiveDegree P S)
    (squareTrace H (R.left.op n) (R.right.op n) (R.weights n) S)
    ((R.weights n).height ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)) t /
      horizontalScale (R.weights n) ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)

theorem SpectralPair.constant_bound (hr : 0 < dimension P S) (ht : transverse P S)
    (hij : meanSpectrum D H hs w i ≤ meanSpectrum D H hs w j)
    {t : ℝ} (h : t ∈ thresholds P 1 S) :
    ∃ M : ℝ, M ≤ 432*(ambientDim P:ℝ)^4 * meanSpectrum D H hs w i *
        meanSpectrum D H hs w j * (projectiveDegree P S:ℝ)^2*t ∧
      Tendsto (R.constant t) atTop (𝓝 M) := by
  have hg := H.dim_lt hs
  have h₀ : 2 ≤ (ambientDim P:ℝ) := by exact_mod_cast (show 2 ≤ ambientDim P by omega)
  have h₁ : (dimension P S:ℝ)+1 ≤ ambientDim P := by exact_mod_cast (Nat.succ_le_of_lt hg)
  have hq : ∀ l, 0 < meanSpectrum D H hs w l := D.sample_positive H hs w ht
  have hn : (Fintype.card (Fin (2*ambientDim P)):ℝ) = 2*ambientDim P := by simp
  have hD : 0 < (projectiveDegree P S : ℝ) :=
    Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
  exact horizontal_spectrum R.weights R.size _ _ hq hn
    ((D.sample H hs w).frequency_range (archEuclidean_rank P) i).2 hij hD hr h₀ h₁
    (normalizedCorrection_nonneg D H hs w i j) (normalizedCorrection_le D H hs w i j)
    (threshold_nonneg H hs h) R.limits.positive
    (fun n => pow_pos (Nat.cast_pos.mpr (R.left.positive n)) 2)
    (fun n => pow_pos (Nat.cast_pos.mpr (R.right.positive n)) 2)
    (R.left.degree_limit hr) (R.right.degree_limit hr) R.limits.left R.limits.right R.limits.total

end SchemeBridge
end

