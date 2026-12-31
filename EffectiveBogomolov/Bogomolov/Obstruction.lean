import Bogomolov.Reduction
import Bogomolov.Projective

/-! Infima over geometric obstructions. The index set is allowed to be
infinite. No particular scheme, degree map or obstruction is postulated. -/
open MeasureTheory
namespace Bogomolov
noncomputable section

def ratio (V d : ℝ) (a : ℕ) : ℝ := (d/V)^((a:ℝ)⁻¹)

theorem ratio_pos {V d : ℝ} (a : ℕ) (hV : 0 < V) (hd : 0 < d) :
    0 < ratio V d a := Real.rpow_pos_of_pos (div_pos hd hV) _

theorem ratio_power {V d : ℝ} {a : ℕ} (ha : 0 < a) (hV : 0 < V) (hd : 0 < d) :
    (ratio V d a)^a = d/V :=
  Real.rpow_inv_natCast_pow (div_pos hd hV).le ha.ne'

theorem ratio_rescale {V d b : ℝ} {a k : ℕ} (ha : 0 < a)
    (hV : 0 < V) (hd : 0 < d) (hb : 0 < b) :
    ratio (b^(k+a)*V) (b^k*d) a = ratio V d a / b := by
  apply (pow_left_inj₀ (ratio_pos a (by positivity) (by positivity)).le
    (div_pos (ratio_pos a hV hd) hb).le ha.ne').mp
  rw [ratio_power ha (by positivity) (by positivity), div_pow, ratio_power ha hV hd, pow_add]
  field_simp

theorem ratio_lower {V d : ℝ} {a : ℕ} (ha : 0 < a) (hV : 1 ≤ V) (hd : 1 ≤ d) :
    1/V ≤ ratio V d a := by
  have hv : 0 < V := by linarith
  have hd' : 0 < d := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (ratio_pos a hv hd').le ha.ne').mp
  rw [ratio_power ha hv hd']
  have hi : 1/V ≤ 1 := (div_le_self (by norm_num) hV)
  exact (pow_le_pow_of_le_one (by positivity) hi ha).trans
    (by rw [pow_one]; exact div_le_div_of_nonneg_right hd hv.le)

def obstruction {ι : Type*} (V : ℝ) (deg : ι → ℝ) (codim : ι → ℕ) :=
  ⨅ i, ratio V (deg i) (codim i)

theorem obstruction_pos {ι : Type*} [Nonempty ι] {V : ℝ} {deg : ι → ℝ} {a : ι → ℕ}
    (hV : 1 ≤ V) (hd : ∀ i, 1 ≤ deg i) (ha : ∀ i, 0 < a i) :
    0 < obstruction V deg a :=
  lt_of_lt_of_le (by have : 0 < V := by linarith
                     exact (one_div_pos.mpr this))
    (le_ciInf fun i => ratio_lower (ha i) hV (hd i))

theorem obstruction_le {ι : Type*} {V : ℝ} {deg : ι → ℝ} {a : ι → ℕ}
    (hV : 0 < V) (hd : ∀ i, 0 < deg i) (i : ι) :
    obstruction V deg a ≤ ratio V (deg i) (a i) :=
  ciInf_le (show BddBelow (Set.range (fun j => ratio V (deg j) (a j))) from by
    refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (ratio_pos (a j) hV (hd j)).le) i

/-- Optimization with possibly fractional degree data. The estimates for
individual obstructions imply positivity of the infimum even without a
uniform integrality lower bound. -/
theorem combine_obstructions {ι : Type*} {V C μ : ℝ} {deg : ι → ℝ} {a : ι → ℕ}
    (i : ι) (hV : 0 < V) (hd : ∀ j, 0 < deg j) (hC : 0 < C)
    (hi : ∀ j, C / ratio V (deg j) (a j) ≤ μ) :
    0 < obstruction V deg a ∧ C / obstruction V deg a ≤ μ ∧
      C * (V/deg i)^((a i:ℝ)⁻¹) ≤ μ := by
  have : Nonempty ι := ⟨i⟩
  have hp (j : ι) := ratio_pos (a j) hV (hd j)
  have hm := lt_of_lt_of_le (div_pos hC (hp i)) (hi i)
  have ho : 0 < obstruction V deg a := by
    apply lt_of_lt_of_le (div_pos hC hm)
    apply le_ciInf
    intro j
    rw [div_le_iff₀ hm,mul_comm]
    exact (div_le_iff₀ (hp j)).mp (hi j)
  have hh := optimize _ C μ hC hm ⟨i⟩ hp hi
  exact ⟨ho,hh,degree_of_obstruction hV (hd i) hC ho (obstruction_le hV hd i) hh⟩

/-- Final *conditional* reduction. The two maps index places and real
Hessian entries. The estimates are uniform for the same polarization and
the same geometric X. This is not the abelian-variety theorem. -/
theorem analytic_reduction {I ι κ X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : X → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (J : Finset κ) (u v : κ → ℝ) (hu : ∀ j ∈ J, 0 < u j) (hv : ∀ j ∈ J, 0 < v j)
    {g r V : ℝ} (hg : 1 ≤ g) (hr : 0 < r) (hrg : r ≤ g)
    (card : (J.card : ℝ) ≤ 2*g^2)
    (deg : I → ℝ) (a : I → ℕ) (self : I) (hV : 0 < V) (hd : ∀ i, 0 < deg i)
    (data : ∀ i : I, ∃ (R : ℝ) (gap : ι → ℝ) (f : κ → ℝ → ℝ),
      0 < R ∧ R^2 = (1/ratio V (deg i) (a i))/(36*Real.pi*g^2)/(16*g) ∧
      (∀ l ∈ s, 1 ≤ gap l) ∧ (∀ j ∈ J, Measurable (f j)) ∧
      (∑ l ∈ s, w l * gap l ≤ 4 * (∑ j ∈ J, ∫ t in Set.Ioi (0:ℝ), |f j t|)) ∧
      (∀ j ∈ J, ∀ t : ℝ, 0 < t →
        BlockInputs s w g r (deg self) (essential h) R (u j) (v j) t (f j t))) :
    0 < obstruction V deg a ∧ baseConstant g / obstruction V deg a ≤ essential h ∧
      baseConstant g * (V/deg self)^((a self:ℝ)⁻¹) ≤ essential h := by
  have hm : 0 ≤ essential h := by
    apply Real.sInf_nonneg
    intro t ht
    obtain ⟨x,hx⟩ := Dense.nonempty (show Dense {x | h x ≤ t} from ht)
    exact (nonneg x).trans hx
  have hg' : 0 < g := by linarith
  apply combine_obstructions self hV hd (by unfold baseConstant; positivity)
  intro i
  obtain ⟨R,gap,f,hR,hrad,hsep,hf,flow,bl⟩ := data i
  exact conditional_estimate s w gap hw mass hsep J u v f hg hr hrg (hd self)
    hm hR (ratio_pos _ hV (hd i)) hrad card hu hv hf flow bl

end
end Bogomolov
