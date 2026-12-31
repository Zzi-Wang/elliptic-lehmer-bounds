import Bogomolov.ArithNormalizedIndex

/-! The full determinant estimate for a fixed pair of integral
approximants. The constants are independent of all choices of
slices, the sign, and the iterate. -/
namespace Bogomolov
open Set NumberField Filter Topology
open scoped Pointwise
noncomputable section

variable {A I F : Type*} [Field F] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    {P : A → I → F} {K : IntermediateField ℚ F} {d : ℕ}
    {S : Set A} (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (v : InfinitePlace K)
    (u w : geoEndRing H) (W : SquareWeights) {r : ℕ} {x y t : ℝ}

def ProjectiveMetricModel.weightedIndexUpper (r k N : ℕ)
    (x y t a B C c c' δ : ℝ) :=
  arithNormalizedIndex W r k N (projectiveDegree P S)
    (D.relativeGap H hs v u w W) (D.sumMass H hs v u w W)
    (D.degreeError H hs v u w W x y) δ
    (rawHorizontal W r k (projectiveDegree P S) (squareTrace H u w W S) x y t B C c c')
    x y a

theorem ProjectiveMetricModel.square_weighted_bound (hd : dimension P S = 1+r)
    (ht : t ∈ thresholds P 1 S) (hx : 0 < x) (hy : 0 < y)
    (hu : ∀ z, canonical P 1 (u.val z) ≤ x * canonical P 1 z)
    (hw : ∀ z, canonical P 1 (w.val z) ≤ y * canonical P 1 z) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (σ : Bool) (k : ℕ) {T : Set A}
      {U : Set (A × A)} {m m' N : ℕ} {c c' target δ a : ℝ},
      SparseFlag (orbitPair P k) S T r m c →
      SparseFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m' c' →
      D.surfaceDegrees H hs v u w W σ k T →
      0 < N → 0 ≤ δ →
      (squareLeft H u W σ k).LineTests (squareRight H u W k) U N target δ
        (arithTwistScale W k x*a) →
      target / arithIndexScale W (1+r) k m m' x y ≤
        D.weightedIndexUpper H hs v u w W (1+r) k N x y t a B C c c' δ := by
  obtain ⟨B,C,hB,hC,h⟩ := raw_horizontal_bound H u w W hs.integral hd ht hx.le hy.le hu hw
  refine ⟨B,C,hB,hC,?_⟩
  intro σ k T U m m' N c c' target δ a hf hl hg hn hδ htest
  exact D.normalized_square_index H hs v u w W hf.flag hl.flag hd hg hx hy hn hδ
    (h σ k hf hl) htest

def ProjectiveMetricModel.weightedIndexLeading (r : ℕ) (x y t a : ℝ) :=
  (1+2*D.relativeGap H hs v u w W) *
    (horizontalLeading r (projectiveDegree P S) (squareTrace H u w W S) (W.height x y) t /
      horizontalScale W x y) +
    4*(projectiveDegree P S:ℝ)^2*D.degreeError H hs v u w W x y*a

theorem ProjectiveMetricModel.weightedIndex_limit (r : ℕ) (x y t a B C : ℝ)
    {c c' δ : ℕ → ℝ} {N : ℕ → ℕ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0))
    (hδ : Tendsto (fun k => N k * δ k / graphScale k) atTop (𝓝 0)) :
    Tendsto (fun k => D.weightedIndexUpper H hs v u w W r k (N k) x y t a B C (c k) (c' k) (δ k))
      atTop (𝓝 (D.weightedIndexLeading H hs v u w W r x y t a)) := by
  have hD : 0 < (projectiveDegree P S:ℝ) :=
    Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)
  have h₁ := ((rawHorizontal_limit W r hD (squareTrace H u w W S) x y t B C hc hc').div_const
    (horizontalScale W x y)).const_mul (1+2*D.relativeGap H hs v u w W)
  have h₂ := (hδ.const_mul (4*(projectiveDegree P S:ℝ)^2 * D.sumMass H hs v u w W)).div_const
    (horizontalScale W x y)
  rw [mul_zero,zero_div] at h₂
  have hl := (h₁.add h₂).add_const
    (4*(projectiveDegree P S:ℝ)^2*D.degreeError H hs v u w W x y*a)
  rw [add_zero] at hl
  exact hl

end
end Bogomolov
