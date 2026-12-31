import Bogomolov.ArithQuotient
import Bogomolov.ArithCorrection
import Mathlib.Tactic.FieldSimp

/-! Vertical self-intersection on one arithmetic fibre.
The input is a finite list of local equations for the components, at
points containing their pairwise intersections. Distinct components
have finite intersection rings. The diagonal is fixed by making the
complete fibre orthogonal to each vertical component. -/
namespace Bogomolov
open Finset Relation
noncomputable section

structure ArithmeticFibre (I Z : Type*) where
  ring : Z → Type*
  [comm : ∀ z, CommRing (ring z)]
  equation : (z : Z) → I → ring z
  mult : I → ℕ
  pos : ∀ i, 0 < mult i
  finite : ∀ z i j, i ≠ j → 0 < cutCard (equation z i) (equation z j)

attribute [local instance] ArithmeticFibre.comm

variable {I Z : Type*} (C : ArithmeticFibre I Z)

def ArithmeticFibre.ratio (x : I → ℝ) (i : I) : ℝ := x i / C.mult i

theorem ArithmeticFibre.mult_pos (i : I) : 0 < (C.mult i:ℝ) := by
  exact_mod_cast C.pos i

theorem ArithmeticFibre.mult_ratio (x : I → ℝ) (i : I) :
    (C.mult i:ℝ) * C.ratio x i = x i := mul_div_cancel₀ _ (C.mult_pos i).ne'

variable [Fintype Z]

def ArithmeticFibre.cross (i j : I) : ℝ :=
  ∑ z, cutLog (C.equation z i) (C.equation z j)

def ArithmeticFibre.weight (i j : I) : ℝ :=
  (C.mult i:ℝ) * C.mult j * C.cross i j

def ArithmeticFibre.Linked (i j : I) : Prop :=
  i ≠ j ∧ ∃ z, Ideal.span {C.equation z i} ⊔ Ideal.span {C.equation z j} ≠ ⊤

def ArithmeticFibre.Connected : Prop := ∀ i j, ReflTransGen C.Linked i j

theorem ArithmeticFibre.weight_symm (i j : I) : C.weight i j = C.weight j i := by
  have he : C.cross i j = C.cross j i := sum_congr rfl fun _ _ => cutLog_comm _ _
  rw [weight,weight,he,mul_comm (C.mult i:ℝ)]

theorem ArithmeticFibre.weight_nonneg (i j : I) : 0 ≤ C.weight i j := by
  have h : 0 ≤ C.cross i j := sum_nonneg fun _ _ => cutLog_nonneg _ _
  unfold weight
  positivity

theorem ArithmeticFibre.weight_pos {i j : I} (hij : C.Linked i j) : 0 < C.weight i j := by
  obtain ⟨h,z,hz⟩ := hij
  exact mul_pos (mul_pos (C.mult_pos i) (C.mult_pos j))
    (sum_pos' (fun _ _ => cutLog_nonneg _ _)
      ⟨z,mem_univ _,(cutLog_positive_iff (C.finite z i j h)).mpr hz⟩)

theorem ArithmeticFibre.graph_connected (hc : C.Connected) : FibreConnected C.weight := by
  intro i j
  induction hc i j with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (C.weight_pos h)

variable [Fintype I]

def ArithmeticFibre.degree (x : I → ℝ) (i : I) : ℝ :=
  fibreLaplacian C.weight (C.ratio x) i / C.mult i

def ArithmeticFibre.inter (x y : I → ℝ) : ℝ := ∑ i, x i * C.degree y i

theorem ArithmeticFibre.degree_eq (x : I → ℝ) (i : I) :
    C.degree x i = ∑ j, C.cross i j * (x j - (C.mult j:ℝ) * C.ratio x i) := by
  rw [degree,fibreLaplacian_apply,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [weight,← C.mult_ratio x j]
  have hi := C.mult_pos i
  field_simp

theorem ArithmeticFibre.inter_eq (x y : I → ℝ) :
    C.inter x y = fibrePair C.weight (C.ratio x) (C.ratio y) := by
  refine sum_congr rfl fun i _ => ?_
  unfold degree ratio
  ring

theorem ArithmeticFibre.inter_symm (x y : I → ℝ) : C.inter x y = C.inter y x := by
  rw [C.inter_eq,C.inter_eq,fibrePair_symm C.weight_symm]


theorem ArithmeticFibre.inter_component [DecidableEq I] (i : I) (y : I → ℝ) :
    C.inter (Pi.single i 1) y = C.degree y i := by
  rw [inter,sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_mul]
  · simp

theorem ArithmeticFibre.distinct [DecidableEq I] {i j : I} (h : i ≠ j) :
    C.inter (Pi.single i 1) (Pi.single j 1) =
      ∑ z, cutLog (C.equation z i) (C.equation z j) := by
  rw [inter_component,degree_eq]
  simp only [ratio,Pi.single_eq_of_ne h,zero_div,mul_zero,sub_zero]
  rw [sum_eq_single j]
  · simp [cross]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,mul_zero]
  · simp

theorem ArithmeticFibre.total_degree (x : I → ℝ) :
    ∑ i, (C.mult i:ℝ) * C.degree x i = 0 := by
  rw [← fibreLaplacian_sum C.weight_symm (C.ratio x)]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ (C.mult_pos i).ne'

theorem ArithmeticFibre.inter_total (x : I → ℝ) :
    C.inter (fun i => C.mult i) x = 0 := C.total_degree x

theorem ArithmeticFibre.energy (x : I → ℝ) :
    2 * C.inter x x = -∑ i, ∑ j, C.weight i j * (C.ratio x j - C.ratio x i)^2 := by
  rw [C.inter_eq,fibrePair_energy C.weight_symm]
  simp only [sq,mul_assoc]

theorem ArithmeticFibre.index (x : I → ℝ) : C.inter x x ≤ 0 := by
  rw [C.inter_eq]
  exact fibrePair_nonpos C.weight_symm C.weight_nonneg _

theorem ArithmeticFibre.equality (hc : C.Connected) (x : I → ℝ) :
    C.inter x x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c * C.mult i := by
  rw [C.inter_eq,fibrePair_zero_iff C.weight_symm C.weight_nonneg (C.graph_connected hc)]
  constructor
  · intro h
    cases isEmpty_or_nonempty I with
    | inl he => exact ⟨0,fun i => isEmptyElim i⟩
    | inr hn =>
      obtain ⟨i⟩ := hn
      exact ⟨C.ratio x i,fun j => by rw [h i j,mul_comm,C.mult_ratio]⟩
  · rintro ⟨c,hc'⟩ i j
    rw [ratio,ratio,hc',hc',mul_div_cancel_right₀ _ (C.mult_pos i).ne',
      mul_div_cancel_right₀ _ (C.mult_pos j).ne']


theorem ArithmeticFibre.inter_add (x y u : I → ℝ) :
    C.inter (x+y) u = C.inter x u + C.inter y u := by
  simp only [inter,Pi.add_apply,add_mul,sum_add_distrib]

theorem ArithmeticFibre.inter_smul (x u : I → ℝ) (r : ℝ) :
    C.inter (r • x) u = r * C.inter x u := by
  simp only [inter,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem ArithmeticFibre.inter_sub (x y u : I → ℝ) :
    C.inter (x-y) u = C.inter x u - C.inter y u := by
  simp only [inter,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem ArithmeticFibre.inter_sub_square (x y : I → ℝ) :
    C.inter (x-y) (x-y) = C.inter x x + C.inter y y - 2*C.inter x y := by
  rw [C.inter_sub,C.inter_symm x,C.inter_symm y,C.inter_sub,C.inter_sub,C.inter_symm y x]
  ring

theorem ArithmeticFibre.shift_total (x y : I → ℝ) (c : ℝ) :
    C.inter (x+c • (fun i => (C.mult i:ℝ))) y = C.inter x y := by
  rw [C.inter_add,C.inter_smul,C.inter_total,mul_zero,add_zero]

theorem ArithmeticFibre.eq_of_table (M : I → I → ℝ)
    (hM : ∀ i j, i ≠ j → M i j = C.cross i j)
    (hF : ∀ i, ∑ j, M i j * (C.mult j:ℝ) = 0) (x : I → ℝ) (i : I) :
    ∑ j, M i j * x j = C.degree x i := by
  rw [C.degree_eq]
  calc
    _ = ∑ j, M i j * (x j - (C.mult j:ℝ)*C.ratio x i) := by
      simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,hF,zero_mul,sub_zero]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        rw [C.mult_ratio,sub_self,mul_zero,mul_zero]
      · rw [hM i j h]

theorem ArithmeticFibre.table_index (M : I → I → ℝ)
    (hM : ∀ i j, i ≠ j → M i j = C.cross i j)
    (hF : ∀ i, ∑ j, M i j * (C.mult j:ℝ) = 0) (x : I → ℝ) :
    ∑ i, x i * (∑ j, M i j * x j) ≤ 0 := by
  simp_rw [C.eq_of_table M hM hF x]
  exact C.index x

end
end Bogomolov
