import SchemeBridge.SpectralPair

/-! Bound on the horizontal term for every actual pair of flags.
The upper envelope converges for any sequence of cuts with
sublinear cost in the graph degree. -/
open Bogomolov NumberField Set Module Filter Topology
open scoped Pointwise
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

variable {D H hs} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j)

def SpectralPair.sizeFactor (n : ℕ) :=
  horizontalScale (R.weights n) ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)

theorem SpectralPair.sizeFactor_pos (n : ℕ) : 0 < R.sizeFactor n := by
  have ha := (R.weights n).ha
  have hb := (R.weights n).hb
  have hx := R.left.positive n
  have hy := R.right.positive n
  unfold sizeFactor horizontalScale
  positivity

def SpectralPair.costScale (n k m m' : ℕ) :=
  (m':ℝ)*m^2*graphScale k^(2*dimension P S+1)*R.sizeFactor n

theorem SpectralPair.costScale_pos (n k : ℕ) {m m' : ℕ} (ha : 0 < m) (hb : 0 < m') :
    0 < R.costScale n k m m' := by
  have hx := R.sizeFactor_pos n
  have hy := graphScale_pos k
  unfold costScale
  positivity

def SpectralPair.signedIndex (n : ℕ) (σ : Bool) (k : ℕ) (U : Set (A × A)) :=
  squareIndex H (R.left.op n) (R.weights n) σ k U

def SpectralPair.testVolume (n : ℕ) (σ : Bool) (k : ℕ) (U : Set (A × A)) :=
  squareVolume H (R.left.op n) (R.weights n) σ k U

def SpectralPair.testBase (n : ℕ) (σ : Bool) (k : ℕ) :=
  squareBase H (R.right.op n) (R.weights n) σ k

theorem SpectralPair.horizontal {r : ℕ} (hr : dimension P S = 1+r)
    {t : ℝ} (ht : t ∈ thresholds P 1 S) (n : ℕ) :
    ∃ f : ℕ → ℝ → ℝ → ℝ,
      (∀ c c' : ℕ → ℝ,
        Tendsto (fun k => c k / graphScale k) atTop (𝓝 0) →
        Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0) →
        Tendsto (fun k => f k (c k) (c' k)) atTop (𝓝 (R.constant t n))) ∧
      ∀ (σ : Bool) (k : ℕ) {T : Set A} {U : Set (A × A)} {m m' : ℕ} {c c' : ℝ},
        SparseFlag (orbitPair P k) S T r m c →
        SparseFlag (R.testBase n σ k) (T ×ˢ T) U 1 m' c' →
        R.testVolume n σ k U ≤ R.costScale n k m m' * f k c c' := by
  let x := (R.left.scale n:ℝ)^2
  let y := (R.right.scale n:ℝ)^2
  let E := squareTrace H (R.left.op n) (R.right.op n) (R.weights n) S
  obtain ⟨B,C,_,_,hb⟩ := raw_horizontal_bound H (R.left.op n) (R.right.op n)
    (R.weights n) hs.integral hr ht (sq_nonneg _) (sq_nonneg _)
    (R.left.dominated n) (R.right.dominated n)
  let g := fun k => rawHorizontal (R.weights n) (dimension P S) k
    (projectiveDegree P S) E x y t B C
  refine ⟨fun k a b => g k a b / graphScale k^(2*dimension P S+1) / R.sizeFactor n, ?_, ?_⟩
  · intro c c' hc hc'
    have hD : 0 < (projectiveDegree P S:ℝ) :=
      Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
    exact (rawHorizontal_limit (R.weights n) (dimension P S) hD E x y t B C hc hc').div_const _
  · intro σ k T U m m' c c' hf hl
    have h := hb σ k hf hl
    rw [← hr] at h
    refine h.trans_eq ?_
    have hk := graphScale_pos k
    have hn := R.sizeFactor_pos n
    change (m':ℝ)*m^2*g k c c' = _
    unfold costScale
    field_simp

end SchemeBridge
end

