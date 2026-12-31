import Bogomolov.HermitianVolume
import Bogomolov.CurvatureBlock

/-! Mixed part of a pair of curvature forms after one degree has
been left free on each factor. Subtracting the two restrictions
removes the contributions carried by a single factor. -/
namespace Bogomolov
open Matrix MeasureTheory
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def mixedSlot (M N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :=
  volumeCross M N - volumeCross M.toBlocks₁₁ N.toBlocks₁₁ -
    volumeCross M.toBlocks₂₂ N.toBlocks₂₂

theorem mixedSlot_block (A A' : Matrix ι ι ℝ) (B B' : Matrix ι κ ℝ)
    (U U' : Matrix κ ι ℝ) (D D' : Matrix κ κ ℝ) :
    mixedSlot (fromBlocks A B U D) (fromBlocks A' B' U' D') =
      (A.trace * D'.trace + A'.trace * D.trace)/4 - ((U * B').trace + (U' * B).trace)/2 := by
  unfold mixedSlot
  change volumeCross _ _ - volumeCross A A' - volumeCross D D' = _
  simp only [volumeCross_formula,trace_fromBlocks,fromBlocks_multiply,trace_add,
    trace_mul_comm B U']
  ring

theorem mixedSlot_sided (A A' : Matrix ι ι ℝ) (D D' : Matrix κ κ ℝ) :
    mixedSlot (fromBlocks A 0 0 D) (fromBlocks A' 0 0 D') =
      (A.trace * D'.trace + A'.trace * D.trace)/4 := by
  simp [mixedSlot_block]

theorem mixedSlot_cross (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ)
    (B : Matrix ι κ ℝ) (U : Matrix κ ι ℝ) :
    mixedSlot (fromBlocks A 0 0 D) (offMatrix B U) = 0 := by
  simp [offMatrix,mixedSlot_block]

theorem mixedSlot_off (B B' : Matrix ι κ ℝ) (U U' : Matrix κ ι ℝ) :
    mixedSlot (offMatrix B U) (offMatrix B' U') =
       detCross (offMatrix B U) (offMatrix B' U')/2 := by
  rw [off_cross,offMatrix,offMatrix,mixedSlot_block]
  simp
  ring

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (A B : Finset ι)

def TorusSample.diagonalBlock (x y : X) :=
  Matrix.fromBlocks (M.rowBlock A x x) 0 0 (M.rowBlock A y y)

omit [DecidableEq ι] in
theorem TorusSample.mixed_off (x y : X) :
    mixedSlot (M.curvatureBlock A x y) (M.curvatureBlock B x y) =
      -(∑ i ∈ A, ∑ j ∈ B, M.entry i j x * M.entry i j y) := by
  have h := mixedSlot_off (M.rowBlock A x y) (M.rowBlock B x y)
    (M.rowBlock A y x) (M.rowBlock B y x)
  refine h.trans ?_
  change detCross (M.curvatureBlock A x y) (M.curvatureBlock B x y)/2 = _
  rw [M.block_cross]
  ring

omit [DecidableEq ι] in
theorem TorusSample.mixed_axis (x y : X) :
    mixedSlot (M.diagonalBlock A x y) (M.diagonalBlock B x y) =
      (M.partialTrace A x * M.partialTrace B y +
        M.partialTrace B x * M.partialTrace A y)/4 := by
  rw [diagonalBlock,diagonalBlock,mixedSlot_sided]
  simp only [rowBlock_trace]

omit [DecidableEq ι] in
theorem TorusSample.mixed_standard (x y : X) :
    mixedSlot (Matrix.fromBlocks 1 0 0 1) (M.diagonalBlock A x y) =
      (Fintype.card κ : ℝ) * (M.partialTrace A x + M.partialTrace A y)/4 := by
  rw [diagonalBlock,mixedSlot_sided,trace_one,rowBlock_trace,rowBlock_trace]
  ring

omit [DecidableEq κ] in
theorem TorusSample.band_degree {q : ι → ℝ} (hQ : MeanDiagonal M.b M.ρ M.T q)
    (D r : ℝ) (i : ι) :
    D/(2*r) * (∫ x, (M.rowBlock (band q i) x x).trace ∂M.ρ) = bandDegree q D r i := by
  simp_rw [M.rowBlock_trace]
  rw [partialTrace_mean _ _ hQ (fun _ h => band_eq q h),bandDegree]
  ring

end
end Bogomolov

