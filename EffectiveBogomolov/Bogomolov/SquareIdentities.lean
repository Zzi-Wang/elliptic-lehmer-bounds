import Bogomolov.SpectralBlock
import Bogomolov.PlaceCovariance

/-! A conditional intersection-theoretic approach to covariance.
The proof of Paper V uses the direct estimates from arithmetic slicing
in SchemeBridge.ArithSlices. -/
namespace Bogomolov
open MeasureTheory Module Real
noncomputable section
variable {E X ι κ V L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]
    [AddCommGroup L] [Module ℝ L]
    (M : V → TorusSample E X ι κ) (w : V → ℝ) (q : ι → ℝ)
    (D r : ℝ) (H : TripleForm L)

structure SquareIdentities where
  S : L
  axis : ι → L
  off : ι → L
  vertical : (V → E → ℝ) → L
  h0 : ι → ℝ
  h : ι → ι → ℝ
  nefS : H.nef S
  nefAxis : ∀ i, H.nef (axis i)
  plus : ∀ i, H.nef (axis i + off i)
  minus : ∀ i, H.nef (axis i - off i)
  diagonal : ∀ j, H.geo S (axis j) = 2*D*bandDegree q D r j
  skew : ∀ j, H.geo S (off j) = 0
  mixed : ∀ i j, H.geo (off i) (axis j) = 0
  block : ∀ i j, H.geo (off i) (off j) =
    -(D^2/r^2) * (∑ l, w l * blockIntegral (M l) (band q i) (band q j) (fun _ => 1))
  square : ∀ i j, H.ar (axis i) (axis i) (axis j) =
    2*(h i i*bandDegree q D r j + h i j*bandDegree q D r i + h i j*bandDegree q D r i)
  product : ∀ i j, H.ar S (axis i) (axis j) =
    2*(h0 i*bandDegree q D r j + h0 j*bandDegree q D r i + h i j*D)
  trivial : ∀ F, ∀ A, H.geo (vertical F) A = 0
  diagonalVariation : ∀ F, (∀ l, Trig (M l).periods (F l)) → ∀ j,
    H.ar (vertical F) S (axis j) =
      D^2/(2*r) * (∑ l, w l * diagonalIntegral (M l) (band q j) (F l))
  blockVariation : ∀ F, (∀ l, Trig (M l).periods (F l)) → ∀ i j,
    H.ar (vertical F) (off i) (off j) =
      -(D^2/r^2) * (∑ l, w l * blockIntegral (M l) (band q i) (band q j) (F l))
  energyVariation : ∀ F, (∀ l, Trig (M l).periods (F l)) → ∀ j,
    -H.ar (vertical F) (vertical F) (axis j) =
      D^2/(4*π*r^2) * (∑ l, w l * verticalIntegral (M l) (band q j) (F l))

variable {M w q D r H} [DecidableEq ι] {g μ : ℝ}

theorem SquareIdentities.covariance (C : SquareIdentities M w q D r H)
    (hw : ∀ l, 0 ≤ w l) (hws : ∑ l, w l = 1)
    (hq : ∀ i, 0 < q i) (hQ : ∀ l, MeanDiagonal (M l).b (M l).ρ (M l).T q)
    (hn : (Fintype.card ι : ℝ) = 2*g)
    (hg : 1 ≤ g) (hr : 1 ≤ r) (hD : 0 < D) (hm : 0 ≤ μ)
    (height : ∀ i, C.h0 i ≤ g*D*μ)
    (mixed : ∀ i j, q i ≤ q j → C.h i j ≤ (24*g^3)*q j*D*μ)
    (index : ∀ j, H.IndexAt (C.axis j + C.off j) ∧ H.IndexAt (C.axis j - C.off j)) :
    PlaceCovariance M w q g r μ := by
  have hrp : 0 < r := by linarith
  intro i j F A G hf h0 hb hG
  let Y (i j : ι) (l : V) :=
    |pairing (M l).b (M l).ρ (M l).p (M l).T i j (F l)|
  let W := C.vertical F
  have ordered (a b : ι) (hab : q a ≤ q b) :
      (∑ l, w l * Y a b l)^4 ≤
        9*g^2*r^4*(24*g^3)*q a*q b^2*μ*A^2*G^2 := by
    have hβ := shift_range q r hq hr a b
    have hα := constant_height_bound H C.S (C.axis a) (C.axis b) (C.off a) (C.off b)
      hg hD hm (hq a) hab
      (bandDegree_pos q D r hq hrp hD a).le (bandDegree_pos q D r hq hrp hD b).le
      (bandDegree_le q D r hn hq hr hD a) (bandDegree_le q D r hn hq hr hD b)
      (height a) (height b) (mixed a a le_rfl) (mixed a b hab) hβ.1 hβ.2
      C.nefS (C.nefAxis b) (C.plus a) (C.minus a) (C.plus b) (C.minus b)
      (C.square a b) (C.product a b)
    have hW : H.ar W C.S (C.axis b) = 0 := by
      rw [show W = C.vertical F from rfl,C.diagonalVariation F hf b]
      simp only [fun l => diagonalIntegral_zero (M l) (band q b) (hf l) (h0 l),
        mul_zero,Finset.sum_const_zero]
    have hz : H.geo (C.off a) (C.off b) +
        shift q r a b * H.geo C.S (C.axis b) = 0 := by
      rw [C.block,C.diagonal]
      exact band_primitive q D r M w hws hQ hrp a b
    have hi := index_polynomial H C.S (C.axis b) (C.off a) (C.off b) W (shift q r a b)
      (index b).1 (index b).2 (C.skew b) (C.mixed a b) hz (C.trivial F) hW
    have he := index_energy_nonneg H (C.axis b) (C.off b) W (index b).1 (index b).2
      (C.trivial F)
    have hl := arch_linear M w hw hD hrp hf (band_self q a) (band_self q b)
      (C.blockVariation F hf a b)
    have hg' := arch_energy M w hw hq hQ hg hr (hq b) (fun _ h => band_eq q h)
      (band_card q hn b) hf hb hG (C.energyVariation F hf b)
    exact square_test_cov w (Y a b) hw hws (mul_nonneg (by norm_num) he) hD hrp
      (fun t => by convert hi (2*t) using 1; unfold W; ring) hα hl hg'
  rcases le_total (q i) (q j) with hij | hij
  · rw [min_eq_left hij,max_eq_right hij]
    exact ordered i j hij
  · have hs : Y j i = Y i j := by
      funext l
      unfold Y pairing projection
      simp only [mul_comm (inner ℝ ((M l).b j) _) (inner ℝ ((M l).b i) _)]
    rw [min_eq_right hij,max_eq_left hij]
    have h := ordered j i hij
    rw [hs] at h
    exact h
end
end Bogomolov
