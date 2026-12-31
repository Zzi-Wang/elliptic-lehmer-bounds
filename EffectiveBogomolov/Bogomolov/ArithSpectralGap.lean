import Bogomolov.ArithMassLimit
import Bogomolov.ArithBandTrace

/-! Convergence of the actual trace discrepancy under simultaneous
rational spectral approximation. Both integral coefficient scales
are allowed to diverge independently. -/
namespace Bogomolov
open Module Filter Topology
noncomputable section

def SquareWeights.productScale (W : SquareWeights) (x y : ℝ) :=
  (W.a*x)*(W.b*y)

def SquareWeights.absoluteGap (W : SquareWeights) (X Y Z x y : ℝ) :=
  |W.signedMass X Y Z - W.splitMass X Y| / W.productScale x y

theorem SquareWeights.productScale_pos (W : SquareWeights) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < W.productScale x y := by
  have := W.ha
  have := W.hb
  unfold productScale
  positivity

theorem WeightLimits.absoluteGap {x y X Y Z s : ℕ → ℝ} {α γ β A B : ℝ}
    {W : ℕ → SquareWeights} (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hX : Tendsto (fun n => X n/x n) atTop (𝓝 A))
    (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 B))
    (hZ : Tendsto (fun n => Z n/(x n*y n)) atTop (𝓝 (β*B))) (ha : 0 < α) (hb : 0 < γ) :
    Tendsto (fun n => (W n).absoluteGap (X n) (Y n) (Z n) (x n) (y n)) atTop (𝓝 0) := by
  have ht := (((h.signedMass hx hy hX hY hZ).sub (h.splitMass hx hy hX hY)).abs).div
    (h.left.mul h.right) (by positivity)
  rw [sub_self,abs_zero,zero_div] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have hs := h.positive n
  rw [Pi.div_apply,← sub_div,abs_div,abs_of_pos (pow_pos hs 2),div_mul_div_comm,
    ← sq,div_div_div_cancel_right₀ (pow_pos hs 2).ne']
  rfl

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def arithMassGap (W : SquareWeights) (Q U V : Module.End ℝ E) :=
  W.massGap (arithAxisTrace Q (polarizationGram U)) (arithAxisTrace Q (polarizationGram V))
    (arithBlockTrace Q (polarizationGram U) (polarizationGram V))

def arithDegreeError (W : SquareWeights) (Q U V : Module.End ℝ E) (x y : ℝ) :=
  W.absoluteGap (arithAxisTrace Q (polarizationGram U)) (arithAxisTrace Q (polarizationGram V))
    (arithBlockTrace Q (polarizationGram U) (polarizationGram V)) x y

theorem arith_spectral_gaps (e : OrthonormalBasis ι ℝ E)
    {Q : Module.End ℝ E} {U V : ℕ → Module.End ℝ E}
    {q : ι → ℝ} {i j : ι} {r : ℝ} {a b s : ℕ → ℝ} {W : ℕ → SquareWeights}
    (hq : ∀ k, 0 < q k) (hr : 0 < r) (he : ∀ k, Q (e k) = (q k/r) • e k)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {f g : ℕ → ι → ℝ}
    (hu : ∀ n k, U n (e k) = (a n*f n k) • e k)
    (hv : ∀ n k, V n (e k) = (b n*g n k) • e k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (if q k = q j then (1:ℝ) else 0)))
    (hw : WeightLimits (fun n => (a n)^2) (fun n => (b n)^2)
      (q i)⁻¹ (q j)⁻¹ ((q i)⁻¹ * shift q r i j) W s) :
    Tendsto (fun n => arithMassGap (W n) Q (U n) (V n)) atTop (𝓝 0) ∧
      Tendsto (fun n => arithDegreeError (W n) Q (U n) (V n) ((a n)^2) ((b n)^2))
        atTop (𝓝 0) := by
  have h₁ := arithAxisTrace_limit e he ha hu hf
  have h₂ := arithAxisTrace_limit e he hb hv hg
  have h₃ := arithBlockTrace_limit e he ha hb hu hv hf hg
  have hx (n) := pow_pos (ha n) 2
  have hy (n) := pow_pos (hb n) 2
  have hi := inv_pos.mpr (hq i)
  have hj := inv_pos.mpr (hq j)
  have hi' := bandDegree_pos q 1 r hq hr one_pos i
  have hj' := bandDegree_pos q 1 r hq hr one_pos j
  exact ⟨hw.massGap hx hy h₁ h₂ h₃ (mul_pos (mul_pos hi hi') (mul_pos hj hj')),
    hw.absoluteGap hx hy h₁ h₂ h₃ hi hj⟩

end
end Bogomolov
