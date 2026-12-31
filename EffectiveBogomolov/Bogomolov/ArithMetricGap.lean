import Bogomolov.ArithOrbitMean
import Bogomolov.ArithSpectralGap
import Bogomolov.ArithSquareMass

/-! The degree defects are evaluated on the original mean operator
divided by dimension. These quantities are independent of the
doubling graph, the slicing degrees, and the choice of sign. -/
namespace Bogomolov
open Set NumberField LinearMap Module Filter Topology
noncomputable section
variable {A I F : Type*} [Field F] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    {P : A → I → F} {K : IntermediateField ℚ F} {d : ℕ}
    {S T : Set A} {U : Set (A × A)}
    (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (v : InfinitePlace K)

def ProjectiveMetricModel.unitMean :=
  (dimension P S:ℝ)⁻¹ • D.sampleMean H hs v

theorem ProjectiveMetricModel.unitMean_eq {T : Set A} (ht : IntegralProper P T)
    (hd : 0 < dimension P S)
    (he : D.sampleMean H hs v = (dimension P S:ℝ) • D.sampleMean H ht v) :
    D.unitMean H hs v = D.sampleMean H ht v := by
  rw [unitMean,he,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]

theorem ProjectiveMetricModel.sample_trace :
    trace ℝ (archEuclidean P) (D.sampleMean H hs v) = 2*(dimension P S:ℝ) := by
  rw [sampleMean,trace_eq_sum_inner _ (D.sample H hs v).b,(D.sample H hs v).mean_trace,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]

theorem ProjectiveMetricModel.unitMean_trace (hd : 0 < dimension P S) :
    trace ℝ (archEuclidean P) (D.unitMean H hs v) = 2 := by
  rw [unitMean,map_smul,smul_eq_mul,D.sample_trace]
  field_simp

theorem ProjectiveMetricModel.unitMean_frame {q : Fin (2*ambientDim P) → ℝ}
    (h : ∀ i, D.sampleMean H hs v ((D.sample H hs v).b i) =
      q i • (D.sample H hs v).b i) (i : Fin (2*ambientDim P)) :
    D.unitMean H hs v ((D.sample H hs v).b i) =
      (q i/dimension P S) • (D.sample H hs v).b i := by
  rw [unitMean,LinearMap.smul_apply,h,smul_smul,div_eq_inv_mul]

variable (u w : geoEndRing H) (W : SquareWeights)

def ProjectiveMetricModel.relativeGap :=
  arithMassGap W (D.unitMean H hs v) (D.realRepresentation H v u) (D.realRepresentation H v w)

def ProjectiveMetricModel.degreeError (x y : ℝ) :=
  arithDegreeError W (D.unitMean H hs v) (D.realRepresentation H v u)
    (D.realRepresentation H v w) x y

def ProjectiveMetricModel.sumMass :=
  let Q := D.unitMean H hs v
  let M := polarizationGram (D.realRepresentation H v u)
  let N := polarizationGram (D.realRepresentation H v w)
  W.signedMass (arithAxisTrace Q M) (arithAxisTrace Q N) (arithBlockTrace Q M N) +
    W.splitMass (arithAxisTrace Q M) (arithAxisTrace Q N)

variable {k r m m' : ℕ} {σ : Bool}

def ProjectiveMetricModel.surfaceDegrees (σ : Bool) (k : ℕ) (T : Set A) : Prop :=
  SurfaceGramDegrees (squareLeft H u W σ k) (squareRight H u W k)
    (squareCutFamily H w W σ k) (T ×ˢ T) W σ
    (graphScale k * projectiveDegree P T) (D.unitMean H hs v)
    (polarizationGram (D.realRepresentation H v u)) (polarizationGram (D.realRepresentation H v w))

theorem ProjectiveMetricModel.square_relative (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) (h : D.surfaceDegrees H hs v u w W σ k T) :
    let a := ((squareLeft H u W σ k).degree U:ℝ)
    let b := ((squareRight H u W k).degree U:ℝ)
    0 ≤ D.relativeGap H hs v u w W ∧ |a-b| = D.relativeGap H hs v u w W*(a+b) :=
  square_cut_relative H u w W hf hl hd h (D.unitMean_trace H hs v (by omega))

theorem ProjectiveMetricModel.square_mass (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) (h : D.surfaceDegrees H hs v u w W σ k T) :
    ((squareLeft H u W σ k).degree U:ℝ) + (squareRight H u W k).degree U =
      arithSurfaceScale (1+r) k m m' (projectiveDegree P S)*D.sumMass H hs v u w W := by
  obtain ⟨ha,hb⟩ := square_cut_mass H u w W hf hl hd h (D.unitMean_trace H hs v (by omega))
  rw [ha,hb,← mul_add]
  rfl

theorem ProjectiveMetricModel.square_error (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) (h : D.surfaceDegrees H hs v u w W σ k T)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |((squareLeft H u W σ k).degree U:ℝ) - (squareRight H u W k).degree U| =
      arithSurfaceScale (1+r) k m m' (projectiveDegree P S) *
        (D.degreeError H hs v u w W x y * W.productScale x y) := by
  obtain ⟨ha,hb⟩ := square_cut_mass H u w W hf hl hd h (D.unitMean_trace H hs v (by omega))
  have hD := Int.cast_pos (R := ℝ) |>.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
  rw [ha,hb,← mul_sub,abs_mul,abs_of_pos (arithSurfaceScale_pos hD hf.pos hl.pos _ _),
    degreeError,arithDegreeError,SquareWeights.absoluteGap,div_mul_cancel₀ _ (W.productScale_pos hx hy).ne']

theorem ProjectiveMetricModel.spectral_gaps
    {q : Fin (2*ambientDim P) → ℝ} {i j : Fin (2*ambientDim P)}
    {u w : ℕ → geoEndRing H} {a b s : ℕ → ℝ} {W : ℕ → SquareWeights}
    (hq : ∀ k, 0 < q k) (hr : 0 < dimension P S)
    (he : ∀ k, D.sampleMean H hs v ((D.sample H hs v).b k) =
      q k • (D.sample H hs v).b k)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {f g : ℕ → Fin (2*ambientDim P) → ℝ}
    (hu : ∀ n k, D.realRepresentation H v (u n) ((D.sample H hs v).b k) =
      (a n*f n k) • (D.sample H hs v).b k)
    (hv : ∀ n k, D.realRepresentation H v (w n) ((D.sample H hs v).b k) =
      (b n*g n k) • (D.sample H hs v).b k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (if q k = q j then (1:ℝ) else 0)))
    (hw : WeightLimits (fun n => (a n)^2) (fun n => (b n)^2)
      (q i)⁻¹ (q j)⁻¹ ((q i)⁻¹ * shift q (dimension P S) i j) W s) :
    Tendsto (fun n => D.relativeGap H hs v (u n) (w n) (W n)) atTop (𝓝 0) ∧
      Tendsto (fun n => D.degreeError H hs v (u n) (w n) (W n) ((a n)^2) ((b n)^2))
        atTop (𝓝 0) :=
  arith_spectral_gaps (D.sample H hs v).b
    (U := fun n => D.realRepresentation H v (u n))
    (V := fun n => D.realRepresentation H v (w n))
    hq (Nat.cast_pos.mpr hr) (D.unitMean_frame H hs v he) ha hb hu hv hf hg hw

end
end Bogomolov
