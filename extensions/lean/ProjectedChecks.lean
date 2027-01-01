import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Real MeasureTheory Set Finset
noncomputable section
namespace ProjectedChecks

/- These results start from numerical hypotheses. In particular they do not
   axiomatize algebraic cycles or prove the heat estimate. -/

/-- Two opposite coefficient divisors subject to the same upper estimate.
    The pair has lattice separation m. The resulting bound has no m. -/
theorem two_vertices {m t lam Q H h L R : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hl : 0 < lam) (hh : 0 < h)
    (hL : L^2 ≤ 4*h*(m*Q/t)*(m*H)) (hR : R^2 ≤ 4*h*(m*Q/t)*(m*H))
    (hsep : 2*m*lam*h/t ≤ |L-R|) :
    h ≤ 4*t*Q/lam^2*H := by
  have hse := pow_le_pow_left₀ (by positivity : 0 ≤ 2*m*lam*h/t) hsep 2
  rw [sq_abs, div_pow] at hse
  have htotal : (2*m*lam*h)^2/t^2 ≤ 16*h*(m*Q/t)*(m*H) :=
    hse.trans (by nlinarith only [hL, hR, sq_nonneg (L+R)])
  field_simp at htotal ⊢
  nlinarith only [htotal]

/-- The choice of tilt makes the term containing the unknown norm equal
    to exactly one eighth of the unknown. -/
theorem tilt_coefficient {n d l : ℝ} (hn : 0 < n) (hd : 0 < d) (hl : 0 < l) :
    (4*n*d/l^2)*(4*n^4)*(l^2/(128*n^5*d)) = 1/8 := by
  field_simp
  ring

theorem combine_tilt {n d l H h mu y : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hl : 0 < l)
    (hup : H ≤ 8*n*mu/(l^2/(128*n^5*d)) + 4*n^4*(l^2/(128*n^5*d))*h)
    (hvertex : h ≤ 4*n*d/l^2*(H+n*y)) :
    h ≤ 4096*(n^7*d^2/l^4*mu) + h/8 + 4*n^2*d/l^2*y := by
  apply hvertex.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hup (n*y))
      (by positivity : 0 ≤ 4*n*d/l^2))
  apply le_of_eq
  field_simp
  ring

/-- Linearization of the square-root cross term and final constant. -/
theorem absorb_norm {n d l h mu : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hl : 0 < l)
    (hh : 0 ≤ h) (hmu : 0 ≤ mu)
    (hcomb : h ≤ 4096*(n^7*d^2/l^4*mu) + h/8 +
                4*n^2*d/l^2*√((n+1)*mu*h)) :
    h ≤ 2^14*(n^7*d^2/l^4*mu) := by
  have hn' : 0 < n := by linarith
  let a := 4*n^2*d/l^2
  have hsq : (a*√((n+1)*mu))^2 ≤ 32*(n^7*d^2/l^4*mu) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hp : n+1 ≤ 2*n^3 := by
      have hpow := pow_le_pow_right₀ hn (show 1 ≤ (3:ℕ) by decide)
      rw [pow_one] at hpow
      linarith
    unfold a
    calc
      _ ≤ (4*n^2*d/l^2)^2*(2*n^3*mu) := by gcongr
      _ = _ := by ring
  have hy : a*√((n+1)*mu*h) ≤ h/4 + 32*(n^7*d^2/l^4*mu) := by
    rw [Real.sqrt_mul (by positivity)]
    nlinarith only [sq_nonneg (√h/2-a*√((n+1)*mu)),Real.sq_sqrt hh,hsq]
  change h ≤ 4096*(n^7*d^2/l^4*mu)+h/8+a*√((n+1)*mu*h) at hcomb
  linarith [show 0 ≤ n^7*d^2/l^4*mu by positivity]

/-- The correction bound and the weighted height comparison are additive
    before the final division. -/
theorem absorb_heat {H b k δ c R M : ℝ} (hM : 0 < M) (hk : 0 ≤ k)
    (hh : H ≤ b*c) (hd : δ ≤ M*c) (hb : 0 < b)
    (hinput : R ≤ H+k*δ) :
    R / (b+k*M) ≤ c := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

/-- Projecting out the connected stabilizer cancels the generic covering
    degree when comparing the normalized geometric degrees. -/
theorem cover_cancellation {V D V' D' q A B : ℝ} (hV : 0 < V) (hD : 0 < D)
    (hD' : 0 < D')
    (hA : 0 < A) (hB : 0 < B)
    (hv : V' = q*V/A) (hd : D' ≤ B*q*D) :
    (V/D)/(A*B) ≤ V'/D' := by
  rw [hv]
  field_simp
  linarith only [hd]


/-- An abelian image of relative codimension a' <= a detects a ratio ≥ 1. -/
theorem abelian_image_ratio {v w t u : ℝ} (hv : 1 ≤ v) (hw : v ≤ w)
    (hu : 0 ≤ u) (ht : u ≤ t) : v^u ≤ w^t := by
  apply le_trans (Real.rpow_le_rpow (by linarith : 0 ≤ v) hw hu)
  exact Real.rpow_le_rpow_of_exponent_le (hv.trans hw) ht

/-- Comparison of the normalized divisor degree with ordinary degree. -/
theorem divisor_step {D d c a r V mu : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hc : 0 ≤ c) (ha : 0 < a) (hr : 1 ≤ r) (hV : a*r ≤ V)
    (hinput : c/(a*d/V) ≤ mu) : c/D ≤ mu := by
  have hp : 0 < V := lt_of_lt_of_le (mul_pos ha (by linarith : 0 < r)) hV
  have hle : a*d/V ≤ D := by
    rw [div_le_iff₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left hV (hd.le.trans hD))
    nlinarith [mul_le_mul_of_nonneg_left hr (mul_pos ha hd).le,
      mul_le_mul_of_nonneg_right hD (mul_pos ha (by linarith : 0 < r)).le]
  exact (div_le_div_of_nonneg_left hc (by positivity : 0 < a*d/V) hle).trans hinput

/-- Full interpolation contradiction after u=P^n. The last term u^(-238)
    majorizes the determinant error. This check includes the weight loss on
    the left and handles the contribution of the extension height. -/
theorem interpolation_contradiction {u mu : ℝ} (hu : 4 ≤ u)
    (hlower : 1/u^10 ≤ mu)
    (hupper : mu/u^120 ≤
      u^60*(1/u^210 + 1/u^240*(u^50*mu) + 1/u^238)) : False := by
  have h0 : 0 < u := by linarith
  have h1 : 1 ≤ u := by linarith
  have hmu : 0 ≤ mu := le_trans (by positivity : 0 ≤ 1/u^10) hlower
  have hnorm : mu ≤ 1/u^30 + mu/u^10 + 1/u^58 := by
    have h := (div_le_iff₀ (by positivity : 0 < u^120)).mp hupper
    refine h.trans (le_of_eq ?_)
    field_simp
  have ha : 4 ≤ u^10 :=
    hu.trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ (10:ℕ) by decide))
  have hb : 4 ≤ u^20 :=
    hu.trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ (20:ℕ) by decide))
  have hc : mu/u^10 ≤ mu/4 := div_le_div_of_nonneg_left hmu (by norm_num) ha
  have hd : 1/u^30 ≤ mu/4 := by
    calc
      _ = (1/u^10)/u^20 := by field_simp
      _ ≤ (1/u^10)/4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hb
      _ ≤ _ := by gcongr
  have he : 1/u^58 ≤ 1/u^30 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ h1 (by decide))
  linarith [show 0 < 1/u^10 by positivity]

/-- Parent-to-child recurrence, with the uniform prefactor absorbed. -/
theorem next_node {q A d : ℝ} {e : ℕ} (hq : 2 ≤ q) (ha : 0 < A)
    (hqa : A ≤ q) (hd : d ≤ q^e) :
    A*(1+d) ≤ q^(e+2) := by
  have h1 : 1 ≤ q^e := one_le_pow₀ (by linarith : 1 ≤ q)
  calc
    _ ≤ A*(2*q^e) := by nlinarith [mul_le_mul_of_nonneg_left hd ha.le]
    _ ≤ q*(q*q^e) := by gcongr
    _ = _ := by ring

/-- An arbitrary finite list of children, allowing repeated components. -/
theorem weighted_cut {ι : Type*} (s : Finset ι) (d : ι → ℝ) (r : ℕ)
    {M D : ℝ} (hm : 0 ≤ M) (hd : 1 ≤ D) (hcut : ∑ i ∈ s, d i ≤ M) :
    (∑ i ∈ s, d i * M^r) ≤ D*M^(r+1) := by
  rw [← Finset.sum_mul, pow_succ, mul_comm (M^r), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcut.trans (le_mul_of_one_le_left hm hd))
    (by positivity)

end ProjectedChecks
end

#print axioms ProjectedChecks.two_vertices
#print axioms ProjectedChecks.tilt_coefficient
#print axioms ProjectedChecks.combine_tilt
#print axioms ProjectedChecks.absorb_norm
#print axioms ProjectedChecks.absorb_heat
#print axioms ProjectedChecks.cover_cancellation
#print axioms ProjectedChecks.abelian_image_ratio
#print axioms ProjectedChecks.divisor_step
#print axioms ProjectedChecks.interpolation_contradiction
#print axioms ProjectedChecks.next_node
#print axioms ProjectedChecks.weighted_cut
