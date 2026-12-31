import Bogomolov.ArithMixedAdd
import Bogomolov.SpectralBlock

/-! The geometric estimate of Paper V, §2, for a limiting pencil.
Only convergence of the two first intersection numbers and the pencil
degree is needed. Log concavity is proved in coordinates. -/
namespace Bogomolov
open Set Real Filter Topology
noncomputable section

theorem arith_spectral_trace {ι : Type*} [Fintype ι] {q : ι → ℝ}
    {g D r : ℝ} (hq : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g)
    (hg : 0 < g) (hD : 0 < D) (hr : 0 < r) {i j : ι} (hij : q i ≤ q j) :
    (1/(g*q j)) * ((bandDegree q D r i + bandDegree q D r j)/D) ≤ 2/r := by
  have hi := hq i
  have hj := hq j
  have h₁ : ((band q i).card:ℝ)*q i ≤ 2*g*q j :=
    mul_le_mul (band_card q hn i) hij hi.le (by positivity)
  have h₂ : ((band q j).card:ℝ)*q j ≤ 2*g*q j :=
    mul_le_mul_of_nonneg_right (band_card q hn j) hj.le
  unfold bandDegree
  field_simp
  linarith

theorem arith_power_limit {r : ℕ} {u v p c t : ℕ → ℝ} {U V H T D : ℝ}
    (hr : 0 < r)
    (hu : Tendsto (fun n => u n / c n) atTop (𝓝 U))
    (hv : Tendsto (fun n => v n / c n) atTop (𝓝 V))
    (hp : Tendsto p atTop (𝓝 H)) (ht : Tendsto t atTop (𝓝 T))
    (hD : 0 < D)
    (bound : ∀ n, 0 ≤ p n ∧ p n ≤
      (t n/c n * ((u n+v n)/D) + 1)^r * D)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (trace : T * ((U+V)/D) ≤ 2 / (r:ℝ)) :
    0 ≤ H ∧ H ≤ Real.exp 2 * D := by
  have h := (((ht.mul ((hu.add hv).div_const D)).add_const 1).pow r).mul_const D
  have h₁ : H ≤ (T*((U+V)/D)+1)^r*D := by
    apply le_of_tendsto_of_tendsto hp h
    filter_upwards with n
    refine (bound n).2.trans_eq ?_
    congr 2
    rw [← add_div]
    ring
  refine ⟨ge_of_tendsto' hp (fun n => (bound n).1),h₁.trans ?_⟩
  have h₂ := Real.add_one_le_exp (2/(r:ℝ))
  apply mul_le_mul_of_nonneg_right _ hD.le
  rw [show Real.exp 2 = Real.exp (2/(r:ℝ))^r by
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity)]]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {Y Z F : Type*} [Field F] [Infinite F] [Fintype Z]
    {R : Y → Z → F} {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {P : ∀ n, Y → I n → F} {Q : ∀ n, Y → J n → F}
    {ι : Type*} [Fintype ι] {q : ι → ℝ}

theorem projectivePencil_limit {d e : ℕ → ℕ}
    (h : ∀ n, RegularSeries R (P n) (d n)) (h' : ∀ n, RegularSeries R (Q n) (e n))
    (hp : ∀ n x, P n x ≠ 0) (hq : ∀ n x, Q n x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ)
    {r : ℕ} (hd : dimension R univ = r) (hr' : 0 < r)
    {g D H : ℝ} (hD : (projectiveDegree R univ:ℝ) = D)
    (hpos : ∀ i, 0 < q i) (hn : (Fintype.card ι:ℝ) = 2*g) (hg : 0 < g)
    {i j : ι} (hij : q i ≤ q j) {c t : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (ht : ∀ n, 0 ≤ t n)
    (hu : Tendsto (fun n => (projectiveMixed (P n) R 1:ℝ) / c n) atTop
      (𝓝 (bandDegree q D r i)))
    (hv : Tendsto (fun n => (projectiveMixed (Q n) R 1:ℝ) / c n) atTop
      (𝓝 (bandDegree q D r j)))
    (hm : Tendsto (fun n => projectivePencilDegree R (P n) (Q n) (t n / c n)) atTop (𝓝 H))
    (ht' : Tendsto t atTop (𝓝 (1/(g*q j)))) :
    0 ≤ H ∧ H ≤ Real.exp 2 * D := by
  have hd₀ : 0 < D := by rw [← hD];exact_mod_cast projectiveDegree_pos R hr hi.1
  have hp' := hpos j
  have hr₀ : 0 < (r:ℝ) := by positivity
  refine arith_power_limit hr' hu hv hm ht' hd₀ ?_ (by positivity)
    (bandDegree_pos q D _ hpos hr₀ hd₀ i).le (bandDegree_pos q D _ hpos hr₀ hd₀ j).le
    (arith_spectral_trace hpos hn hg hd₀ hr₀ hij)
  intro n
  have h₁ := projectivePencil_estimate (h n) (h' n) (hp n) (hq n) hr hi hd hr'
    (div_nonneg (ht n) (hc n).le)
  rwa [hD] at h₁

end
end Bogomolov
