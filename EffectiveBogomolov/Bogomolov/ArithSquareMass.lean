import Bogomolov.ArithSurfaceDegrees

/-! Exact normalization of both signed degrees by the product
of the cut multiplicities and the graph scale. -/
namespace Bogomolov
open Set Module
open scoped Pointwise
noncomputable section

variable {A I F E : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : A → I → F} {S T : Set A} {U : Set (A × A)} {k r m m' : ℕ} {σ : Bool}
    {Q M N : Module.End ℝ E} (H : PolarizedModel P) (u v : geoEndRing H) (W : SquareWeights)

def arithSurfaceScale (r k m m' : ℕ) (D : ℝ) :=
  2*m'*(m * (graphScale k)^r*D)^2

theorem arithSurfaceScale_pos {D : ℝ} (hd : 0 < D) (hm : 0 < m) (hm' : 0 < m') (r k : ℕ) :
    0 < arithSurfaceScale r k m m' D := by
  unfold arithSurfaceScale
  have := graphScale_pos k
  positivity

omit [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
include H in
theorem arith_orbit_scale (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) :
    graphScale k * projectiveDegree P T =
      m * (graphScale k)^(1+r) * projectiveDegree P S := by
  rw [(hf.orbit_degree H hd).2,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Int.cast_natCast,pow_add,pow_one]
  unfold graphScale
  ring

theorem square_cut_mass (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r)
    (h : SurfaceGramDegrees (squareLeft H u W σ k) (squareRight H u W k)
      (squareCutFamily H v W σ k) (T ×ˢ T) W σ
      (graphScale k * projectiveDegree P T) Q M N)
    (hq : LinearMap.trace ℝ E Q = 2) :
    let c := arithSurfaceScale (1+r) k m m' (projectiveDegree P S)
    let x := arithAxisTrace Q M
    let y := arithAxisTrace Q N
    let z := arithBlockTrace Q M N
    ((squareLeft H u W σ k).degree U:ℝ) = c * W.signedMass x y z ∧
    ((squareRight H u W k).degree U:ℝ) = c * W.splitMass x y := by
  obtain ⟨h₁,h₂⟩ := square_cut_degrees_real H u v W hf hl hd
  have h₃ := h.cut hq h₁ h₂
  rw [arith_orbit_scale H hf hd] at h₃
  exact h₃

theorem square_cut_relative (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r)
    (h : SurfaceGramDegrees (squareLeft H u W σ k) (squareRight H u W k)
      (squareCutFamily H v W σ k) (T ×ˢ T) W σ
      (graphScale k * projectiveDegree P T) Q M N)
    (hq : LinearMap.trace ℝ E Q = 2) :
    let a := ((squareLeft H u W σ k).degree U:ℝ)
    let b := ((squareRight H u W k).degree U:ℝ)
    let ρ := W.massGap (arithAxisTrace Q M) (arithAxisTrace Q N) (arithBlockTrace Q M N)
    0 ≤ ρ ∧ |a-b| = ρ*(a+b) := by
  obtain ⟨ha,hb⟩ := square_cut_mass H u v W hf hl hd h hq
  have hD := Int.cast_pos (R := ℝ) |>.mpr (projectiveDegree_pos P H.nonzero hf.start_integral.1)
  have hp := Int.cast_pos (R := ℝ) |>.mpr ((squareLeft H u W σ k).degree_pos hl.integral.1)
  have hp' := Int.cast_pos (R := ℝ) |>.mpr ((squareRight H u W k).degree_pos hl.integral.1)
  exact arith_massGap_exact (arithSurfaceScale_pos hD hf.pos hl.pos _ _) ha hb hp hp'

end
end Bogomolov
