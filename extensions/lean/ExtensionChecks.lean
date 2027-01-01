import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Real MeasureTheory Set Finset
noncomputable section
namespace BogomolovExtensions

/- Independent scalar lemmas for the three geometric arguments.
   No arithmetic intersection or variety is axiomatized in this file. -/

/-- The numerical step after Cauchy-Schwarz on the primitive pairing.
    u,v are the two normalized degrees, a,b the two mixed heights.
    h is the top height, w the mixed intersection being bounded. -/
theorem primitive_cross {u v a b h w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hp : (w - u*b - v*a + u*v*h)^2 ≤ (2*u*a) * (2*v*b)) :
    w ≤ 2 * (u*b + v*a) := by
  have h1 : (2*u*a) * (2*v*b) ≤ (u*b + v*a)^2 := by
    nlinarith [sq_nonneg (u*b - v*a)]
  have h2 : w - u*b - v*a + u*v*h ≤ u*b + v*a :=
    le_of_sq_le_sq (hp.trans h1) (by positivity)
  linarith [show 0 ≤ u*v*h by positivity]

/-- The quadratic estimate used for log-concave coordinate deletion. -/
theorem log_sub_lower {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    -w - w^2 ≤ log (1-w) := by
  have hw2 : w^2 ≤ 1/4 := by nlinarith
  have hw3 : w^3 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right hw2 hw]
  have hpoly : 0 ≤ 1 - w - w^2 - w^3 := by linarith
  have hlog := Real.quadratic_le_exp_of_nonneg (x := w+w^2) (by positivity)
  have hz : 0 < 1-w := by linarith
  have hbound : 1 ≤ (1-w) * exp (w+w^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hlog hz.le)
    nlinarith only [mul_nonneg (sq_nonneg w) hpoly]
  rw [Real.le_log_iff_exp_le hz, show -w-w^2 = -(w+w^2) by ring, Real.exp_neg,
      inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  exact hbound

theorem log_add_lower {u : ℝ} (hu : 0 ≤ u) :
    u - u^2/2 ≤ log (1+u) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg hu)
  rw [le_div_iff₀ (by positivity : 0 < u + 2)]
  nlinarith [show 0 ≤ u^3 by positivity]

/-- t is the reciprocal of the codimension of the obstruction. -/
theorem deletion_loss {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : u+v ≤ 1/2) :
    -(3/2)*(u+v)^2 ≤ log (1-(u+t*v)) + log (1+u) + t * log (1+v) := by
  have h0 : u+t*v ≤ u+v := by nlinarith
  have h1 := log_sub_lower (w := u+t*v) (by positivity) (h0.trans hs)
  have h2 := log_add_lower hu
  have h3 := mul_le_mul_of_nonneg_left (log_add_lower hv) ht
  have hs1 : (u+t*v)^2 ≤ (u+v)^2 := by
    exact pow_le_pow_left₀ (by positivity) h0 _
  have hs2 : t*v^2 ≤ v^2 := by nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg v)]
  nlinarith [mul_nonneg hu hv]

/-- A separate loss for the multi-affine case, with z the weighted v. -/
theorem deletion_multiaffine {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hv' : v < 1) (ht : 0 ≤ t) (hs : u+t*v ≤ 1/2) :
    -2*(t*v)*(u+t*v) ≤
      log (1-(u+t*v)) - log (1-u) - t * log (1-v) := by
  have h1 : 0 < 1-(u+t*v) := by linarith
  have h2 : 0 < 1-u := by nlinarith
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h2)
  rw [log_div h1.ne' h2.ne', inv_div] at h3
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1-v by linarith)
  have h5 : -2*(t*v)*(u+t*v) ≤ (1 - (1-u)/(1-(u+t*v))) + t*v := by
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ (t*v)*(u+t*v) by positivity)
      (show 0 ≤ 1-2*(u+t*v) by linarith)]
  linarith [mul_le_mul_of_nonneg_left h4 ht]

/-- Weighted Cauchy-Schwarz in the angular diffusion estimate.
    w may absorb the length of each weighted boundary-order vector. -/
theorem diffusion_floor {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * |u i|)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (u i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i) * |u i|)
  simpa only [← mul_assoc, ← sq, Real.sq_sqrt (hw _), mul_pow, sq_abs] using h

/-- Exact mass of one possible spectral transition in logarithmic time. -/
theorem kernel_mass (z : ℝ) :
    (∫ x : ℝ, exp ((-1/16) * |x-z|)) = 32 := by
  rw [integral_sub_right_eq_self (fun x : ℝ => exp ((-1/16) * |x|)) z,
      integral_comp_abs (f := fun x : ℝ => exp ((-1/16) * x)),
      integral_exp_mul_Ioi (by norm_num : (-1:ℝ)/16 < 0)]
  norm_num

/-- After x = log t, E = -log ε and zᵢ = log(R/γᵢ), the profile
    min(ε,δ(t))^(1/8) equals exp(-max(E,|x-zᵢ|)/8) for a nearest centre.
    This bound uses no spacing or condition-number assumption. -/
theorem log_time_bound {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (E : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x, ∃ i ∈ s, f x ≤ exp (-max E |x-z i| / 8)) :
    Integrable f ∧ (∫ x, f x) ≤ 32 * (s.card : ℝ) * exp (-E/16) := by
  let k (i : ι) (x : ℝ) := exp (-E/16) * exp ((-1/16) * |x-z i|)
  have hk (i : ι) (_ : i ∈ s) : Integrable (k i) := by
    have hi : Integrable (fun x : ℝ => exp ((-1/16) * |x-z i|)) := by
      by_contra he
      have h := integral_undef he
      rw [kernel_mass] at h
      norm_num at h
    exact hi.const_mul _
  have hkint := integrable_finsetSum s hk
  have hs (x : ℝ) : f x ≤ ∑ i ∈ s, k i x := by
    obtain ⟨i, hi, h⟩ := hb x
    refine h.trans (le_trans ?_ (Finset.single_le_sum
      (f := fun j => k j x) (fun j _ => by unfold k; positivity) hi))
    unfold k
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_max_left E |x-z i|, le_max_right E |x-z i|]
  have hint := hkint.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (hp x)]; exact hs x))
  refine ⟨hint, (integral_mono hint hkint hs).trans ?_⟩
  rw [integral_finsetSum s hk]
  simp only [k, integral_const_mul, kernel_mass, Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)


/-- A triangular convolution bound. The product hypothesis is the
    no-gap log-concavity inequality with outer indices 0 and i+j. -/
theorem zero_atom_bound (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∀ i j, p 0 * p (i+j) ≤ p i * p j)
    (hs : ∑ i ∈ range (N+1), p i = 1) :
    p 0 * (1 + ∑ i ∈ range (N+1), (i:ℝ) * p i) ≤ 1 := by
  have heq (n : ℕ) :
      (∑ i ∈ range (n+1), (i:ℝ) * p i) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), p (i+(j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ (f := fun i =>
        ∑ j ∈ range (n+1-i), p (i+(j+1)))]
      have ht (i : ℕ) (hi : i ∈ range n) :
          (∑ j ∈ range (n+1-i), p (i+(j+1))) =
          (∑ j ∈ range (n-i), p (i+(j+1))) + p (n+1) := by
        have hi' := mem_range.mp hi
        rw [show n+1-i = n-i+1 by omega, sum_range_succ, show i+(n-i+1) = n+1 by omega]
      rw [sum_congr rfl ht, sum_add_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        show n+1-n = 1 by omega, sum_range_one, zero_add]
      ring
  have h0 : p 0 + ∑ i ∈ range N, p (i+1) = 1 := by
    rw [sum_range_succ' p N] at hs
    linarith
  have h1 : ∑ i ∈ range N, p i ≤ 1 := by
    rw [sum_range_succ] at hs
    linarith [hp N]
  have h2 : p 0 * (∑ i ∈ range (N+1), (i:ℝ) * p i) ≤
      (∑ i ∈ range N, p i) * ∑ i ∈ range N, p (i+1) := by
    rw [heq, mul_sum, sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ j ∈ range (N-i), p i * p (j+1) := sum_le_sum (fun j _ => hm i (j+1))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.sub_le _ _)) (fun j _ _ => mul_nonneg (hp _) (hp _))
  have h3 := mul_le_mul_of_nonneg_right h1
    (sum_nonneg (s := range N) (f := fun i => p (i+1)) (fun i _ => hp _))
  linarith

/-- Rank-one lower bound on a torus extension, from the numerical
    inequalities in the boundary and strip comparison. -/
theorem elliptic_strip_obstruction {H m : ℝ}
    (hm : 1 - 2*H/(1/10000) - 1/8 - 4 * √H - √(512/10000) ≤ m)
    (hstrip : 256*m ≤ 64) :
    1/1000000 < H := by
  by_contra! he
  have ha : √H ≤ (1:ℝ)/1000 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have hb : √((512:ℝ)/10000) ≤ (1:ℝ)/4 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

/-- Reassemble the diagonal and all missing-direction mixed corrections.
    w i = τᵢ² hᵢ and z i = pᵢ/τᵢ. -/
theorem cross_correction {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w z : ι → ℝ) :
    (∑ i ∈ s, w i * z i / 4) +
      (∑ i ∈ s, ∑ j ∈ s.erase i, w i * z j / 12) =
    ∑ i ∈ s, w i * ((∑ j ∈ s, z j) + 2*z i) / 12 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_erase_add _ z hi]
  ring

/-- Corrected scalar loss, where x = τ Q and τ = 1/(8 r² (Q+P)). -/
theorem nonsplit_loss {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x)
    (h : 8*r^2*x ≤ 1) :
    r/3 * ((2*r+4)*x+x^2) < 1/2 := by
  have hr0 : 0 ≤ r := by linarith
  have h0 : r*x ≤ r^2*x := by nlinarith [mul_le_mul_of_nonneg_right hr hx]
  have h1 : x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hr hx]
  have h2 : r*x^2 ≤ r*x := by nlinarith [mul_nonneg (mul_nonneg hr0 hx) (sub_nonneg.mpr h1)]
  nlinarith

/-- Hadamard upper and lower estimates after taking the two extrema. -/
theorem theta_frame {L U small large c : ℝ}
    (ha : 4*U ≤ c+U+3*large) (hb : L+3*small ≤ c+4*L) :
    U ≤ large+c/3 ∧ small-c/3 ≤ L := by
  constructor <;> linarith

end BogomolovExtensions
end

#print axioms BogomolovExtensions.primitive_cross
#print axioms BogomolovExtensions.log_sub_lower
#print axioms BogomolovExtensions.log_add_lower
#print axioms BogomolovExtensions.deletion_loss
#print axioms BogomolovExtensions.deletion_multiaffine
#print axioms BogomolovExtensions.diffusion_floor
#print axioms BogomolovExtensions.kernel_mass
#print axioms BogomolovExtensions.log_time_bound
#print axioms BogomolovExtensions.zero_atom_bound
#print axioms BogomolovExtensions.elliptic_strip_obstruction
#print axioms BogomolovExtensions.cross_correction
#print axioms BogomolovExtensions.nonsplit_loss
#print axioms BogomolovExtensions.theta_frame
