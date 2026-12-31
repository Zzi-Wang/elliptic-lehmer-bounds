import Bogomolov.ArithFibre

/-! A horizontal equation meets the whole special fibre in the
logarithm of the order of its reduction ring. Two equations of equal
degree have a canonical centered vertical correction. -/
namespace Bogomolov
open Finset
noncomputable section
attribute [local instance] ArithmeticFibre.comm
variable {I Z : Type*} [Fintype I] [Fintype Z] (C : ArithmeticFibre I Z)

def ArithmeticFibre.horizontal (a : (z : Z) → C.ring z) (i : I) :=
  ∑ z, cutLog (a z) (C.equation z i)

def ArithmeticFibre.ProperCut (a : (z : Z) → C.ring z) : Prop :=
  ∀ z i, IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a z}) (C.equation z i)) ∧
    0 < cutCard (a z) (C.equation z i)

def ArithmeticFibre.parameter (z : Z) := ∏ i, C.equation z i ^ C.mult i

def ArithmeticFibre.baseDegree (a : (z : Z) → C.ring z) :=
  ∑ z, cutLog (a z) (C.parameter z)

def ArithmeticFibre.mass (d : I → ℝ) := ∑ i, (C.mult i:ℝ) * d i

theorem ArithmeticFibre.horizontal_mass {a : (z : Z) → C.ring z} (ha : C.ProperCut a) :
    C.mass (C.horizontal a) = C.baseDegree a := by
  simp only [mass,horizontal,mul_sum,baseDegree,parameter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => (cutLog_prod_powers _ _ _ _
    (fun i _ => (ha z i).1) (fun i _ => (ha z i).2)).symm

theorem ArithmeticFibre.horizontal_reduction {a : (z : Z) → C.ring z} (ha : C.ProperCut a)
    (π u : (z : Z) → C.ring z) (hu : ∀ z, IsUnit (u z))
    (he : ∀ z, π z = u z * C.parameter z) :
    C.mass (C.horizontal a) = ∑ z, cutLog (a z) (π z) := by
  rw [C.horizontal_mass ha]
  refine sum_congr rfl fun z _ => ?_
  rw [he z]
  simpa only [one_mul] using (cutLog_unit_mul (a z) (C.parameter z) isUnit_one (hu z)).symm

def ArithmeticFibre.correction (hc : C.Connected) (d : I → ℝ) (i : I) : ℝ :=
  C.mult i * fibreCorrection C.weight_symm C.weight_nonneg (C.graph_connected hc)
    (fun j => C.mult j * d j) i

theorem ArithmeticFibre.correction_spec (hc : C.Connected) {d : I → ℝ} (hd : C.mass d = 0) :
    let y := C.correction hc d
    (∑ i, C.ratio y i) = 0 ∧ ∀ i, d i + C.degree y i = 0 := by
  let e := fun j => (C.mult j:ℝ) * d j
  let x := fibreCorrection C.weight_symm C.weight_nonneg (C.graph_connected hc) e
  have hx : C.ratio (C.correction hc d) = x := by
    funext i
    rw [ratio,correction,mul_comm (C.mult i:ℝ),mul_div_cancel_right₀ _ (C.mult_pos i).ne']
  obtain ⟨hz,he⟩ := fibreCorrection_spec C.weight_symm C.weight_nonneg
    (C.graph_connected hc) (d := e) hd
  intro y
  refine ⟨by rw [hx]; exact hz,fun i => ?_⟩
  rw [degree,hx]
  apply mul_left_cancel₀ (C.mult_pos i).ne'
  rw [mul_add,mul_div_cancel₀ _ (C.mult_pos i).ne',mul_zero]
  exact he i

theorem ArithmeticFibre.correction_unique (hc : C.Connected) {d y : I → ℝ}
    (hd : C.mass d = 0) (hy : (∑ i, C.ratio y i) = 0)
    (he : ∀ i, d i + C.degree y i = 0) :
    y = C.correction hc d := by
  let e := fun j => (C.mult j:ℝ) * d j
  have hh (i : I) : e i + fibreLaplacian C.weight (C.ratio y) i = 0 := by
    have h := congrArg ((C.mult i:ℝ) * ·) (he i)
    simpa only [degree,mul_add,mul_div_cancel₀ _ (C.mult_pos i).ne',mul_zero] using h
  have h := fibreCorrection_unique C.weight_symm C.weight_nonneg
    (C.graph_connected hc) (d := e) hd hy hh
  funext i
  rw [← C.mult_ratio y i,h]
  rfl


def ArithmeticFibre.self (H : ℝ) (d y : I → ℝ) : ℝ :=
  H + 2 * (∑ i, y i * d i) + C.inter y y

theorem ArithmeticFibre.self_identity {d x : I → ℝ} (he : ∀ i, d i + C.degree x i = 0)
    (H : ℝ) (y : I → ℝ) :
    C.self H d y = H - C.inter x x + C.inter (y-x) (y-x) := by
  have h : ∑ i, y i * d i = -C.inter y x := by
    rw [inter,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [add_eq_zero_iff_eq_neg.mp (he i),mul_neg]
  rw [self,h,C.inter_sub_square]
  ring

theorem ArithmeticFibre.self_maximal (hc : C.Connected) {d : I → ℝ}
    (hd : C.mass d = 0) (H : ℝ) (y : I → ℝ) :
    let x := C.correction hc d
    C.self H d y ≤ C.self H d x ∧
      (C.self H d y = C.self H d x ↔ ∃ c : ℝ, ∀ i, y i = x i + c * C.mult i) := by
  intro x
  have he := (C.correction_spec hc hd).2
  rw [C.self_identity he H y,C.self_identity he H x]
  have hz : C.inter (x-x) (x-x) = 0 := by simp [inter]
  rw [hz,add_zero]
  refine ⟨add_le_of_nonpos_right (C.index _),?_⟩
  rw [add_eq_left,C.equality hc]
  refine exists_congr fun c => forall_congr' fun i => ?_
  rw [Pi.sub_apply,sub_eq_iff_eq_add,add_comm]

theorem ArithmeticFibre.orthogonal_lift (hc : C.Connected)
    {a b : (z : Z) → C.ring z} (ha : C.ProperCut a) (hb : C.ProperCut b)
    (hd : C.baseDegree a = C.baseDegree b) :
    let d := C.horizontal a - C.horizontal b
    ∃! y : I → ℝ, (∑ i, C.ratio y i) = 0 ∧ ∀ i, d i + C.degree y i = 0 := by
  intro d
  have h : C.mass d = 0 := by
    have e : C.mass d = C.mass (C.horizontal a) - C.mass (C.horizontal b) := by
      simp only [d,mass,Pi.sub_apply,mul_sub,sum_sub_distrib]
    rw [e,C.horizontal_mass ha,C.horizontal_mass hb,hd,sub_self]
  exact ⟨C.correction hc d,C.correction_spec hc h,
    fun _ hy => C.correction_unique hc h hy.1 hy.2⟩

end
end Bogomolov
