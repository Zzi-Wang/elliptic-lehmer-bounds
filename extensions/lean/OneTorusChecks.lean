import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Real MeasureTheory Set Finset
noncomputable section
namespace OneTorusChecks

/- Internal arithmetic and analytic reductions.
   No geometric or arithmetic intersection assertion is introduced as an axiom.
   The interfaces below list explicitly what must be supplied by those arguments. -/

/-- A nonnegative quadratic on the whole line, including a zero leading coefficient. -/
theorem quadratic_discriminant {c a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ c + t*b + t^2*a) : b^2 ≤ 4*a*c := by
  rcases ha.eq_or_lt with hz | hp
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    · have hx := h ((-c-1)/b)
      rw [div_mul_cancel₀ _ hb] at hx
      linarith
  · have hx := h (-b/(2*a))
    field_simp at hx
    nlinarith only [hx]

/-- The flat pairing and two translated boundary tests control the extension norm.
    All geometric mixed numbers have been divided by D. -/
theorem boundary_cost {rp lam p H H₀ H₁ L₀ L₁ h : ℝ}
    (hr : 0 < rp) (hl : 0 < lam) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hb : H₀ + H₁ ≤ 2*H)
    (ht₀ : ∀ t : ℝ, 0 ≤ H₀+t*L₀+t^2*(h*p))
    (ht₁ : ∀ t : ℝ, 0 ≤ H₁+t*L₁+t^2*(h*p))
    (hpair : 2*lam*h/rp ≤ |L₀-L₁|) :
    h ≤ 4*rp^2*p*H/lam^2 := by
  have hsq₀ := quadratic_discriminant (mul_nonneg hh hp) ht₀
  have hsq₁ := quadratic_discriminant (mul_nonneg hh hp) ht₁
  have hd : (L₀-L₁)^2 ≤ 16*h*p*H := by
    nlinarith only [hsq₀, hsq₁, sq_nonneg (L₀+L₁),
      mul_le_mul_of_nonneg_left hb (mul_nonneg hh hp)]
  have hd' := pow_le_pow_left₀ (by positivity : 0 ≤ 2*lam*h/rp) hpair 2
  rw [sq_abs, div_pow] at hd'
  have hq := (div_le_iff₀ (sq_pos_of_pos hr)).mp (hd'.trans hd)
  rw [le_div_iff₀ (sq_pos_of_pos hl)]
  rcases hh.eq_or_lt with eq | pos
  · subst h
    have hH : 0 ≤ H := by
      have h0 := ht₀ 0
      have h1 := ht₁ 0
      linarith
    rw [zero_mul]
    positivity
  · apply le_of_mul_le_mul_left _ pos
    nlinarith only [hq]

/-- Absorption after scaling the toric weight. The assumptions correspond to
    the nef expansion, the preceding boundary bound and the chosen small p. -/
theorem absorb_boundary {r lam p H h mu : ℝ}
    (hr : 0 ≤ r) (hl : 0 < lam) (hH : 0 ≤ H)
    (hflat : h ≤ 4*r^2*p*H/lam^2)
    (hsmall : 64*r^3*p ≤ lam^2) (hlin : H ≤ 4*mu + 2*r*h) :
    H ≤ 5*mu := by
  have hf := (le_div_iff₀ (sq_pos_of_pos hl)).mp hflat
  have hcost : 16*r*h ≤ H := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
    nlinarith only [mul_le_mul_of_nonneg_left hf hr, mul_le_mul_of_nonneg_right hsmall hH]
  linarith

/-- The nef completion of the boundary permits a primitive square estimate
    without expanding any non-nef higher powers. -/
theorem completed_square {q h h₀ p c : ℝ}
    (hne : 0 ≤ q + 2*p*h + p^2*h₀ + 4*p*c) :
    -(q-2*p*h+p^2*h₀) ≤ 4*p*(h+c) := by
  linarith

/-- The analytic cost of two one-dimensional Stokes identities.
    b is the angular resolution, s is the strip width. -/
theorem angle_from_flux {I U V W p b s a c : ℝ}
    (hp : 0 < p) (hb : 0 ≤ b)
    (hparts : 2*p*I = -U + V)
    (hstokes : V = -b*W)
    (hvol : |U| ≤ a) (hcollar : |W| ≤ 3*c/s) :
    |I| ≤ (a + 3*b*c/s)/(2*p) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*p), mul_comm, ← abs_of_pos
    (by positivity : 0 < 2*p), ← abs_mul, hparts, hstokes]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_neg, abs_of_nonneg hb]
  have h := mul_le_mul_of_nonneg_left hcollar hb
  rw [← mul_div_assoc, show b*(3*c) = 3*b*c by ring] at h
  exact add_le_add hvol h

/-- The radial and angular gradients are perpendicular in every unitary
    tangent frame, even when the radial differential vanishes. -/
theorem perpendicular {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, (x i * (-y i) + y i * x i)) = 0 ∧
    (∑ i ∈ s, ((-y i)^2+(x i)^2)) = ∑ i ∈ s, ((x i)^2+(y i)^2) := by
  constructor
  · exact Finset.sum_eq_zero fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- At logarithmic time u=log(t/R), z=log(1/p), this is the exact
    integral of the two early terms and the late term after division by
    epsilon^(1/6). The separated form exposes integrability at both endpoints. -/
theorem profile_mass (z : ℝ) (hz : 0 ≤ z) :
    (∫ u : ℝ in (0:ℝ)..z, exp ((1/4)*u) * exp ((-1/4)*z)) +
      (∫ u : ℝ in (0:ℝ)..z, exp ((-1/4)*u)) +
      (∫ v : ℝ in Ioi 0, exp ((-1/6)*v) * (1+exp ((-1/4)*z))) =
        14-2*exp ((-1/4)*z) := by
  have h1 : (0:ℝ) < 1/4 := by norm_num
  have h2 : (-1:ℝ)/4 < 0 := by norm_num
  have h3 : (-1:ℝ)/6 < 0 := by norm_num
  rw [intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_mul_Iic h1 0)
        (integrableOn_exp_mul_Iic h1 z),
      ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_Ioi h2 0) hz,
      integral_mul_const, integral_exp_mul_Iic h1, integral_exp_mul_Iic h1,
      integral_exp_mul_Ioi h2, integral_exp_mul_Ioi h2, integral_exp_mul_Ioi h3]
  have he : exp ((1/4)*z) * exp ((-1/4)*z) = 1 := by
    rw [← Real.exp_add, show (1:ℝ)/4*z+(-1/4)*z=0 by ring, Real.exp_zero]
  simp only [mul_zero, Real.exp_zero]
  linarith

/-- Integrable gain when reducing the smoothing radius in a single angle. -/
theorem refinement_mass (z : ℝ) :
    (∫ u : ℝ in Iic z, exp ((1/2)*u)) = 2 * exp ((1/2)*z) := by
  rw [integral_exp_mul_Iic (by norm_num : (0:ℝ)<1/2)]
  ring

/-- Conversion between the weighted and original angular scales.
    ell is p_0 and the abelian scale has been divided by R. -/
theorem radius_identity {p ell u : ℝ} (hp : 0 < p) (he : 0 < ell) :
    (ell*u)/(ell/p)/p = u := by
  field_simp

/-- The level measure can be extracted from a pair of different weights
    without any assumption on how close the underlying subvariety is to a product. -/
theorem extract_level (p q a b : ℝ) :
    (a + p*q*b) - (a + (p/2)*q*b) = p*q*b/2 := by
  ring

/-- The loss of the ordinary degree ratio when only the toric weight changes. -/
theorem tilted_ratio {D E t : ℝ} (hD : 0 < D) (hE : 0 ≤ E)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t ≤ t*(D+E)/(D+t*E) ∧ t*(D+E)/(D+t*E) ≤ 1 := by
  have hp : 0 < D+t*E := by positivity
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ t*E by positivity)]
  · nlinarith

section Box
variable {ι : Type*} [DecidableEq ι]

def cornerMonomial (s J T : Finset ι) (w : ι → ℝ) : ℝ :=
  (∏ i ∈ s \ T, (if i ∈ J then w i else 1)) *
  ∏ i ∈ T, (if i ∈ J then w i / 2 else 1)

/-- The signed box difference annihilates every missing-variable monomial. -/
theorem box_monomial (s J : Finset ι) (w : ι → ℝ) (hJ : J ⊆ s) :
    (∑ T ∈ s.powerset, (-1:ℝ)^T.card * cornerMonomial s J T w) =
       if J=s then ∏ i ∈ s, (w i/2) else 0 := by
  simp only [cornerMonomial, ← mul_assoc]
  rw [← Finset.prod_sub (fun i => if i ∈ J then w i else (1:ℝ))
                        (fun i => if i ∈ J then w i/2 else (1:ℝ)) s]
  split_ifs with heq
  · subst J
    apply prod_congr rfl
    intro i hi
    simp only [hi, ↓reduceIte]
    ring
  · have hsub : ¬s ⊆ J := fun h => heq (Subset.antisymm hJ h)
    obtain ⟨i,hi,hno⟩ := Finset.not_subset.mp hsub
    exact prod_eq_zero hi (by simp [hno])

/-- Coefficient extraction for every finite number of active weights, applied
    after evaluating a measure-valued polynomial on a fixed test function. -/
theorem box_extract (s : Finset ι) (w : ι → ℝ) (c : Finset ι → ℝ) :
    (∑ T ∈ s.powerset, (-1:ℝ)^T.card *
      ∑ J ∈ s.powerset, c J * cornerMonomial s J T w) =
       c s * ∏ i ∈ s, (w i/2) := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ J ∈ s.powerset, c J * (if J=s then ∏ i ∈ s, (w i/2) else 0) := by
        refine sum_congr rfl (fun J hJ => ?_)
        rw [← box_monomial s J w (mem_powerset.mp hJ), mul_sum]
        apply sum_congr rfl
        intro T _
        ring
    _ = _ := by simp [mul_ite]

end Box

/-- Exponent transfer in the one-active-direction corollary.  Here B bounds
    the loss from the degree comparison and x is the extracted mass xi. -/
theorem active_power_transfer {K l x B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hBK : B ≤ K) (hx : l^2 ≤ K^3 * x) :
    l^68 * (K^1451 * B) ≤ K^1561 * (l^2 * x^33) := by
  have k0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have x0 : 0 ≤ x := by
    by_contra! h
    exact (not_lt_of_ge (le_trans (sq_nonneg l) hx)) (mul_neg_of_pos_of_neg (by positivity) h)
  have h33 := pow_le_pow_left₀ (sq_nonneg l) hx 33
  rw [mul_pow, ← pow_mul, ← pow_mul] at h33
  calc
    l^68 * (K^1451 * B) =
        l^2 * (l^2)^33 * (K^1451 * B) := by rw [← pow_mul, ← pow_add]
    _ ≤ l^2 * (K^(3*33) * x^33) * (K^1451 * K) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h33 (sq_nonneg l))
        (mul_le_mul_of_nonneg_left hBK (by positivity)) (by positivity) (by positivity)
    _ = K^(3*33+1451+1) * (l^2 * x^33) := by
      rw [pow_add, pow_add, pow_one]
      have arrange (p q u v w : ℝ) : p * (q * u) * (v * w) = q * v * w * (p * u) := by
        ac_rfl
      exact arrange _ _ _ _ _
    _ ≤ K^1561 * (l^2 * x^33) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by decide)) (by positivity)

end OneTorusChecks
end

#print axioms OneTorusChecks.quadratic_discriminant
#print axioms OneTorusChecks.boundary_cost
#print axioms OneTorusChecks.absorb_boundary
#print axioms OneTorusChecks.completed_square
#print axioms OneTorusChecks.angle_from_flux
#print axioms OneTorusChecks.perpendicular
#print axioms OneTorusChecks.profile_mass
#print axioms OneTorusChecks.refinement_mass
#print axioms OneTorusChecks.radius_identity
#print axioms OneTorusChecks.extract_level
#print axioms OneTorusChecks.tilted_ratio
#print axioms OneTorusChecks.box_monomial
#print axioms OneTorusChecks.box_extract

#print axioms OneTorusChecks.active_power_transfer
