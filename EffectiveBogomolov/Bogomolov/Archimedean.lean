import Bogomolov.Vertical
import Bogomolov.IntersectionBounds

/-! Archimedean estimates in real coordinates. Twice the complex matrix
trace is the real trace, including multiplicities in the tangent frame. -/
namespace Bogomolov
open MeasureTheory Module Real
noncomputable section

variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]
    (M : V → TorusSample E X ι κ) (w : V → ℝ)
    {q : ι → ℝ} {g r μ D u v C G : ℝ} {F : V → E → ℝ}

theorem arch_linear (hw : ∀ l, 0 ≤ w l) (hD : 0 < D) (hr : 0 < r)
    (hf : ∀ l, Trig (M l).periods (F l))
    {i j : ι} {A B : Finset ι} (hi : i ∈ A) (hj : j ∈ B)
    {b : ℝ} (he : b = -(D^2/r^2) * (∑ l, w l * blockIntegral (M l) A B (F l))) :
    (2*D^2/r^2) *
      (∑ l, w l * |pairing (M l).b (M l).ρ (M l).p (M l).T i j (F l)|^2) ≤ -(2*b) := by
  rw [he,show ∀ y : ℝ, -(2*(-(D^2/r^2)*y)) = 2*D^2/r^2*y by intro; ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (blockIntegral_lower (M l) A B (hf l) hi hj) (hw l)) (by positivity)

variable [DecidableEq ι]

theorem TorusSample.tangent_integrable (N : TorusSample E X ι κ) (hq : ∀ i, 0 < q i)
    (hQ : MeanDiagonal N.b N.ρ N.T q) {f : E → ℝ} (hf : Trig N.periods f) :
    Integrable (tangentSq N.T N.p f) N.ρ := by
  choose a ha using fun i => (hf.direction (N.b i)).bounded
  let B := ∑ i, |a i| * width q 1 1 i
  apply (energy_bound N.b N.ρ N.p N.hp N.hT N.ortho hq hQ.diag one_pos one_pos hf
    (B := B) _).1
  intro i y
  have h (k : ι) := width_pos one_pos zero_le_one hq k
  rw [le_div_iff₀ (h i)]
  exact (mul_le_mul_of_nonneg_right ((ha i y).trans (le_abs_self _)) (h i).le).trans
    (Finset.single_le_sum (f := fun i => |a i| * width q 1 1 i)
      (fun j _ => mul_nonneg (abs_nonneg _) (h j).le) (Finset.mem_univ i))

theorem arch_energy (hw : ∀ l, 0 ≤ w l) (hq : ∀ i, 0 < q i)
    (hQ : ∀ l, MeanDiagonal (M l).b (M l).ρ (M l).T q)
    (hg : 1 ≤ g) (hr : 1 ≤ r) (hv : 0 < v)
    {B : Finset ι} (hB : ∀ j ∈ B, q j = v) (hn : (B.card:ℝ) ≤ 2*g)
    (hf : ∀ l, Trig (M l).periods (F l)) (hb : ∀ l y, |F l y| ≤ C)
    (hG : (∑ l, w l * ∫ x, tangentSq (M l).T (M l).p (F l) x ∂(M l).ρ) ≤ G^2)
    {e : ℝ} (he : e = D^2/(4*π*r^2) * (∑ l, w l * verticalIntegral (M l) B (F l))) :
    4*e ≤ 2*g*v*D^2*C^2*G^2 := by
  have hgp : 0 < g := by linarith
  have hrp : 0 < r := by linarith
  let J (l : V) := ∫ x, tangentSq (M l).T (M l).p (F l) x ∂(M l).ρ
  have hJ (l : V) : 0 ≤ J l :=
    integral_nonneg fun _ => by unfold tangentSq; positivity
  have hstep (l : V) : verticalIntegral (M l) B (F l) ≤ 4*g*v*C^2 * J l := by
    have h := verticalIntegral_le (M l) B (hf l) (hb l)
      ((M l).tangent_integrable hq (hQ l) (hf l))
    rw [partialTrace_mean (M l) B (hQ l) hB] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hJ l))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hn hv.le]
  have hs : (∑ l, w l * verticalIntegral (M l) B (F l)) ≤ 4*g*v*C^2*G^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 4*g*v*C^2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [mul_left_comm _ (w l)]
    exact mul_le_mul_of_nonneg_left (hstep l) (hw l)
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D^2/(4*π*r^2))) (by norm_num : (0:ℝ) ≤ 4))
  have hπ : 2 ≤ π*r^2 := by
    exact (show 2 ≤ π by linarith [Real.pi_gt_three]).trans
      (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ hr))
  calc
    _ = 2/(π*r^2)*(2*g*v*D^2*C^2*G^2) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hπ)

end
end Bogomolov
