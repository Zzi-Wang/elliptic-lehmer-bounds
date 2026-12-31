import Bogomolov.ArithRawIndex

/-! Normalize the arithmetic index by both slicing multiplicities,
the graph scale and the three chosen tensor powers. -/
namespace Bogomolov
open Set NumberField Filter Topology
open scoped Pointwise
noncomputable section

def arithIndexScale (W : SquareWeights) (r k m m' : ℕ) (x y : ℝ) :=
  m'*(m:ℝ)^2*graphScale k^(2*r+1)*horizontalScale W x y

def arithTwistScale (W : SquareWeights) (k : ℕ) (x : ℝ) :=
  graphScale k*(W.a*x)

def arithNormalizedIndex (W : SquareWeights) (r k N : ℕ)
    (D ρ mass gap δ V x y t : ℝ) :=
  (1+2*ρ) * (V / graphScale k^(2*r+1) / horizontalScale W x y) +
    4*D^2*mass*(N*δ/graphScale k) / horizontalScale W x y + 4*D^2*gap*t

theorem arith_horizontalScale_pos (W : SquareWeights) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < horizontalScale W x y := by
  have := W.ha
  have := W.hb
  unfold horizontalScale
  positivity

theorem arithIndexScale_pos (W : SquareWeights) (r k : ℕ) {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < arithIndexScale W r k m m' x y := by
  have := graphScale_pos k
  have := arith_horizontalScale_pos W hx hy
  unfold arithIndexScale
  positivity

theorem arith_index_scale (W : SquareWeights) (r k N : ℕ) {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') (D ρ mass gap δ V t : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    arithRawIndex r k m m' N D ρ mass (gap*W.productScale x y) δ
      (m'*(m:ℝ)^2*V) (arithTwistScale W k x*t) / arithIndexScale W r k m m' x y =
      arithNormalizedIndex W r k N D ρ mass gap δ V x y t := by
  have hL := graphScale_pos k
  have ha := W.ha
  have hb := W.hb
  unfold arithRawIndex arithSurfaceScale arithTwistScale arithIndexScale
    arithNormalizedIndex horizontalScale SquareWeights.productScale
  dsimp only
  rw [pow_succ (graphScale k) (2*r),mul_comm 2 r,pow_mul]
  field_simp
  ring

variable {A I F : Type*} [Field F] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    {P : A → I → F} {K : IntermediateField ℚ F} {d : ℕ}
    {S T : Set A} {U : Set (A × A)}
    (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (v : InfinitePlace K)
    (u w : geoEndRing H) (W : SquareWeights)
    {k r m m' N : ℕ} {σ : Bool} {c c' target δ a x y Z : ℝ}

theorem ProjectiveMetricModel.normalized_square_index
    (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) (h : D.surfaceDegrees H hs v u w W σ k T)
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < N) (hδ : 0 ≤ δ)
    (hV : squareVolume H u W σ k U ≤ m'*(m:ℝ)^2*Z)
    (ht : (squareLeft H u W σ k).LineTests (squareRight H u W k) U N target δ
      (arithTwistScale W k x*a)) :
    target / arithIndexScale W (1+r) k m m' x y ≤
      arithNormalizedIndex W (1+r) k N (projectiveDegree P S)
        (D.relativeGap H hs v u w W) (D.sumMass H hs v u w W)
        (D.degreeError H hs v u w W x y) δ Z x y a := by
  have h₁ := D.raw_square_index H hs v u w W hf hl hd h hx hy hn hδ hV ht
  exact (div_le_div_of_nonneg_right h₁ (arithIndexScale_pos W (1+r) k hf.pos hl.pos hx hy).le).trans_eq
    (arith_index_scale W _ _ _ hf.pos hl.pos _ _ _ _ _ _ _ hx hy)

end
end Bogomolov
