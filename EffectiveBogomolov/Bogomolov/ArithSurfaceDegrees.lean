import Bogomolov.ArithSignedDegree
import Bogomolov.ArithSurfaceGram

/-! Evaluation of the two cut degrees from the five ordinary
surface degrees. The two off-diagonal signs give the same answer. -/
namespace Bogomolov
open Set Module
open scoped Pointwise
noncomputable section

def SquareWeights.signedMass (W : SquareWeights) (x y z : ℝ) :=
  (W.a*x + W.p)*(W.b*y + W.l) - (W.a:ℝ)*W.b*z

def SquareWeights.splitMass (W : SquareWeights) (x y : ℝ) :=
  (W.a*x + W.q)*(W.b*y + W.l)

def SquareWeights.massGap (W : SquareWeights) (x y z : ℝ) :=
  |W.signedMass x y z - W.splitMass x y| / (W.signedMass x y z + W.splitMass x y)

theorem SquareWeights.mass_difference (W : SquareWeights) (x y z : ℝ) :
    W.signedMass x y z - W.splitMass x y =
      ((W.p:ℝ)-W.q)*(W.b*y+W.l) - (W.a:ℝ)*W.b*z := by
  unfold signedMass splitMass
  ring

variable {Y E F : Type*} [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : SquareWeights} {σ : Bool} {Q M N : Module.End ℝ E}
    {A B L : SectionFamily Y F} {T U : Set Y} {m : ℕ} {D : ℝ}

structure SurfaceGramDegrees (A B L : SectionFamily Y F) (T : Set Y)
    (W : SquareWeights) (σ : Bool) (D : ℝ) (Q M N : Module.End ℝ E) : Prop where
  left : (A.degree T:ℝ) = 2*D^2 *
    arithSurfaceGram Q (arithPadded M W.a W.p) (arithSigned σ M W.a)
  right : (B.degree T:ℝ) = 2*D^2 * arithSurfaceGram Q (arithPadded M W.a W.q) 0
  base : (L.degree T:ℝ) = 2*D^2 *
    arithSurfaceGram Q (arithPadded N W.b W.l) (arithSigned σ N W.b)
  leftBase : ((A+L).degree T:ℝ) = 2*D^2 *
    arithSurfaceGram Q (arithPadded M W.a W.p + arithPadded N W.b W.l)
      (arithSigned σ M W.a + arithSigned σ N W.b)
  rightBase : ((B+L).degree T:ℝ) = 2*D^2 *
    arithSurfaceGram Q (arithPadded M W.a W.q + arithPadded N W.b W.l)
      (arithSigned σ N W.b)

theorem SurfaceGramDegrees.cut (h : SurfaceGramDegrees A B L T W σ D Q M N)
    (hq : LinearMap.trace ℝ E Q = 2)
    (ha : 2*(A.degree U:ℝ) = m*(((A+L).degree T:ℝ)-A.degree T-L.degree T))
    (hb : 2*(B.degree U:ℝ) = m*(((B+L).degree T:ℝ)-B.degree T-L.degree T)) :
    (A.degree U:ℝ) = 2*m*D^2 *
      W.signedMass (arithAxisTrace Q M) (arithAxisTrace Q N) (arithBlockTrace Q M N) ∧
    (B.degree U:ℝ) = 2*m*D^2 * W.splitMass (arithAxisTrace Q M) (arithAxisTrace Q N) := by
  rw [h.leftBase,h.left,h.base,← mul_sub,← mul_sub,arithSurfaceGram_signed hq] at ha
  rw [h.rightBase,h.right,h.base,← mul_sub,← mul_sub,arithSurfaceGram_split hq] at hb
  unfold SquareWeights.signedMass SquareWeights.splitMass
  constructor <;> linarith

theorem arith_massGap_eq {a b c x y : ℝ} (hc : 0 < c) (ha : a = c*x) (hb : b = c*y) :
    |a-b| / (a+b) = |x-y| / (x+y) := by
  rw [ha,hb,← mul_sub,← mul_add,abs_mul,abs_of_pos hc,mul_div_mul_left _ _ hc.ne']

theorem arith_massGap_exact {a b c x y : ℝ} (hc : 0 < c) (ha : a = c*x) (hb : b = c*y)
    (hp : 0 < a) (hq : 0 < b) :
    0 ≤ |x-y| / (x+y) ∧ |a-b| = (|x-y| / (x+y))*(a+b) := by
  rw [← arith_massGap_eq hc ha hb,div_mul_cancel₀ _ (by positivity)]
  exact ⟨by positivity,rfl⟩

end
end Bogomolov
