import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Bogomolov
noncomputable section

/-- The infimum definition for a space with its given topology. In the
geometric application this is the Zariski topology on algebraic points. -/
def essential {X : Type*} [TopologicalSpace X] (h : X → ℝ) : ℝ :=
  sInf {t : ℝ | Dense {x : X | h x ≤ t}}

theorem essential_lower {X : Type*} [TopologicalSpace X] (h : X → ℝ)
    (exists_dense : ∃ t : ℝ, Dense {x : X | h x ≤ t}) {b : ℝ}
    (gap : ∀ t : ℝ, t < b → ¬ Dense {x : X | h x ≤ t}) : b ≤ essential h :=
  le_csInf exists_dense (fun t ht => le_of_not_gt (fun hlt => gap t hlt ht))

/-- The discriminant step after averaging the two primitive tests. -/
theorem quadratic {a b e : ℝ}
    (h : ∀ t : ℝ, a + 2*t*b - t^2*e ≤ 0) (he : 0 ≤ e) :
    b^2 ≤ (-a)*e := by
  rcases he.eq_or_lt with hz | he
  · subst e
    by_cases hb : b = 0
    · simp [hb]
    have hh := h ((1-a)/(2*b))
    have heq : 2*((1-a)/(2*b))*b = 1-a := by field_simp
    rw [heq] at hh
    linarith
  · have ht := mul_nonpos_of_nonpos_of_nonneg (h (b/e)) he.le
    have hi : (a + 2*(b/e)*b - (b/e)^2*e)*e = a*e+b^2 := by
      field_simp
      ring
    rw [hi] at ht
    linarith

/-- Cost of a single observation set in the convention TV ≤ 2. -/
theorem test_gap {p q v : ℝ} (hp : 3/4 ≤ p) (hq : q ≤ 1/4)
    (hv : |(2*p-1)-(2*q-1)| ≤ v) : 1 ≤ v := by
  have := (le_abs_self _).trans hv
  linarith

/-- Average over archimedean places with a single global test. -/
theorem weighted_gap {ι : Type*} (s : Finset ι) (w p q v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, 3/4 ≤ p i) (hq : ∀ i ∈ s, q i ≤ 1/4)
    (test : ∀ i ∈ s, |(2*p i-1)-(2*q i-1)| ≤ v i) :
    1 ≤ ∑ i ∈ s, w i * v i := by
  calc
    1 = ∑ i ∈ s, w i := mass.symm
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      le_mul_of_one_le_right (hw i hi) (test_gap (hp i hi) (hq i hi) (test i hi))

/-- The time integrand after using the larger eigenvalue. -/
theorem cancel_large {x y s R : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s)
    (hR : 0 < R) :
    x * y / (R * Real.sqrt (s + y^2)) ≤ x / R := by
  have hr : y ≤ Real.sqrt (s+y^2) := by
    exact (Real.sqrt_sq hy.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  rw [div_le_div_iff₀ (by positivity) hR]
  calc
    _ = x * (R*y) := by ring
    _ ≤ _ := by gcongr

/-- Extract the fourth power in the heat estimate. -/
theorem heat_scale {μ t K : ℝ} (hm : 0 ≤ μ) (ht : 0 < t) (hk : 0 < K)
    (h : 1 ≤ K * (μ/t) ^ ((1:ℝ)/4)) :
    t / K^4 ≤ μ := by
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 4
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ μ/t)] at h4
  norm_num at h4
  rw [div_le_iff₀ (by positivity)]
  have ha := (le_div_iff₀ ht).mp (show 1 ≤ K^4 * μ/t by rw [mul_div_assoc]; exact h4)
  linarith

/-- Optimization over all geometric obstructions once each tubular
test has been evaluated. The index set may be infinite. -/
theorem optimize {ι : Type*} (δ : ι → ℝ) (K μ : ℝ)
    (hK : 0 < K) (hμ : 0 < μ)
    (hne : Nonempty ι) (hd : ∀ i, 0 < δ i)
    (bound : ∀ i, K / δ i ≤ μ) :
    K / iInf δ ≤ μ := by
  have h : K / μ ≤ iInf δ := le_ciInf fun i =>
    (div_le_iff₀ hμ).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (hd i)).mp (bound i))
  exact (div_le_iff₀ (lt_of_lt_of_le (div_pos hK hμ) h)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hμ).mp h)

/-- Geometric obstruction implies the precise degree exponent, by evaluating
at X. No attainment of the infimum is needed. -/
theorem degree_of_obstruction {V D C μ δ : ℝ} {c : ℕ}
    (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hd : 0 < δ)
    (hX : δ ≤ (D/V)^((c:ℝ)⁻¹)) (h : C / δ ≤ μ) :
    C * (V/D)^((c:ℝ)⁻¹) ≤ μ := by
  have hi : V/D = (D/V)⁻¹ := (inv_div _ _).symm
  rw [hi, Real.inv_rpow (div_pos hD hV).le, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left hC.le hd hX).trans h

def baseConstant (g : ℝ) : ℝ := 1/(576 * Real.pi * 512^4 * g^23)
def improvedConstant (g : ℝ) : ℝ := 1/(64 * Real.pi * 128^4 * g^9)

/-- Scalar consequence of the heat-flow estimate with the radius from §5.
The geometric estimates are explicit premises. -/
theorem tube_to_height {μ g δ : ℝ} (hm : 0 ≤ μ) (hg : 0 < g) (hd : 0 < δ)
    (h : 1 ≤ 512*g^5 * (μ / ((1/δ)/(36*Real.pi*g^2)/(16*g))) ^ ((1:ℝ)/4)) :
    baseConstant g / δ ≤ μ := by
  have h₁ := heat_scale hm (by positivity) (by positivity) h
  convert h₁ using 1
  unfold baseConstant
  field_simp
  ring

/-- Appendix A. The estimate for heat variation with a factorial ratio
suffices for the advertised polynomial constant. -/
theorem improved_tube_to_height {μ g δ f : ℝ} (hm : 0 ≤ μ) (hg : 0 < g)
    (hd : 0 < δ) (hf : 1/g ≤ f)
    (h : 1 ≤ 128*g^2 * (μ / (f/δ/(64*Real.pi))) ^ ((1:ℝ)/4)) :
    improvedConstant g / δ ≤ μ := by
  have hf' := lt_of_lt_of_le (by positivity : 0 < 1/g) hf
  have h₁ := heat_scale hm (by positivity) (by positivity) h
  calc
    improvedConstant g / δ = ((1/g)/δ/(64*Real.pi))/(128*g^2)^4 := by
      unfold improvedConstant
      field_simp

    _ ≤ _ := le_trans (by gcongr) h₁

/-- The product step in the second proof, with the complementary
eigenvalues bounded above by one. -/
theorem conormal_product {c : ℕ} (k q : Fin c → ℝ) {μ B F : ℝ}
    (hc : c ≠ 0) (hm : 0 ≤ μ) (hB : 0 < B) (hF : 0 < F)
    (hq : ∀ i, 0 < q i)
    (rankBound : ∀ i, B * q i ≤ μ * k i)
    (degreeBound : (∏ i, k i) ≤ F * (∏ i, q i)) :
    B * (1/F)^((c:ℝ)⁻¹) ≤ μ := by
  have hprod := Finset.prod_le_prod₀
    (s := Finset.univ) (f := fun i => B * q i) (g := fun i => μ * k i)
    (fun i _ => (mul_pos hB (hq i)).le) (fun i _ => rankBound i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod
  have qpos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => hq i
  have hpow : B^c ≤ μ^c * F := by
    apply le_of_mul_le_mul_right _ qpos
    rw [mul_assoc]
    exact hprod.trans (mul_le_mul_of_nonneg_left degreeBound (pow_nonneg hm c))
  apply (pow_le_pow_iff_left₀ (by positivity) hm hc).mp
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hc, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ hF).mpr hpow

end
end Bogomolov
