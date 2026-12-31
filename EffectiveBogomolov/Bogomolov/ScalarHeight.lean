import Bogomolov.AbsoluteHeight
import Mathlib.Algebra.MvPolynomial.Funext

/-! Heights on affine charts. An infinite bounded subset of the algebraic
closure is constructed from roots of 2 of all positive orders. -/
namespace Bogomolov
open Module
noncomputable section
variable {F I : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def scalarHeight (x : F) := absHeight ![x,1]

theorem scalarHeight_nonneg (x : F) : 0 ≤ scalarHeight x := absHeight_nonneg _

theorem scalarHeight_coe (K : IntermediateField ℚ F) [NumberField K] (y : K) :
    scalarHeight (y : F) = Height.logHeight₁ y / finrank ℚ K := by
  have h : ![(y : F),1] = fun i => (![y,1] i : F) := by
    funext i
    fin_cases i <;> rfl
  rw [scalarHeight,h,absHeight_coe,normalizedHeight,Height.logHeight₁_eq_logHeight]

theorem scalarHeight_mul (x y : F) :
    scalarHeight (x*y) ≤ scalarHeight x + scalarHeight y := by
  obtain ⟨K,_,a,b,ha,hb⟩ := common_field (fun _ : Unit => x) (fun _ : Unit => y)
  rw [show x = (a () : F) from congrFun ha (), show y = (b () : F) from congrFun hb ()]
  change scalarHeight ((a () * b () : K) : F) ≤ _
  rw [scalarHeight_coe,scalarHeight_coe,scalarHeight_coe,← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le ..) (by positivity)

theorem scalarHeight_add (x y : F) :
    scalarHeight (x+y) ≤ Real.log 2 + scalarHeight x + scalarHeight y := by
  obtain ⟨K,_,a,b,ha,hb⟩ := common_field (fun _ : Unit => x) (fun _ : Unit => y)
  rw [show x = (a () : F) from congrFun ha (), show y = (b () : F) from congrFun hb ()]
  change scalarHeight ((a () + b () : K) : F) ≤ _
  rw [scalarHeight_coe,scalarHeight_coe,scalarHeight_coe]
  have h := Height.logHeight₁_add_le (a ()) (b ())
  rw [NumberField.totalWeight_eq_finrank] at h
  have hk : 0 < finrank ℚ K := Module.finrank_pos
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (finrank ℚ K : ℝ))).trans
    (le_of_eq (by rw [add_div, add_div]; field_simp))

theorem scalarHeight_pow (x : F) (n : ℕ) : scalarHeight (x^n) = n * scalarHeight x := by
  have h : ![x^n,1] = ![x,1] ^ n := by
    funext i
    fin_cases i <;> simp
  unfold scalarHeight
  rw [h,absHeight_pow]

theorem scalarHeight_neg (x : F) : scalarHeight (-x) = scalarHeight x := by
  have h := congrArg scalarHeight (show (-x)^2 = x^2 by ring)
  rw [scalarHeight_pow,scalarHeight_pow] at h
  norm_num at h
  linarith

theorem absHeight_le_sum [Fintype I] (x : I → F) :
    absHeight x ≤ ∑ i, scalarHeight (x i) := by
  classical
  let K := fieldOfCoords x
  let a := coords x
  let w (i : I) := ![a i, (1:K)]
  have hw (i : I) : w i ≠ 0 := Function.ne_iff.mpr ⟨1,one_ne_zero⟩
  let sel (i j : I) : Fin 2 := if j = i then 0 else 1
  have eq : (fun i => ∏ j, w j (sel i j)) = a := by
    funext i
    rw [Finset.prod_eq_single i]
    · simp [w,sel]
    · exact fun j _ hji => by simp [w,sel,hji]
    · simp
  have h := Height.logHeight_comp_le sel (fun u : I → Fin 2 => ∏ j, w j (u j))
  change Height.logHeight (fun i => ∏ j, w j (sel i j)) ≤ _ at h
  rw [eq,Height.logHeight_fun_prod_eq hw] at h
  have hs (i : I) : scalarHeight (x i) = Height.logHeight (w i) / finrank ℚ K := by
    rw [← Height.logHeight₁_eq_logHeight (a i)]
    exact scalarHeight_coe K (a i)
  simp_rw [hs]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem scalarHeight_eval (p : MvPolynomial I F) (M : ℝ) :
    ∃ B : ℝ, ∀ y : I → F, (∀ i, scalarHeight (y i) ≤ M) →
      scalarHeight (MvPolynomial.eval y p) ≤ B := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨scalarHeight c, fun _ _ => by simp⟩
  | add p q ip iq =>
    obtain ⟨B,hB⟩ := ip
    obtain ⟨C,hC⟩ := iq
    refine ⟨Real.log 2 + B + C, fun y hy => ?_⟩
    rw [map_add]
    exact (scalarHeight_add ..).trans (by gcongr; exact hB y hy; exact hC y hy)
  | mul_X p i ip =>
    obtain ⟨B,hB⟩ := ip
    refine ⟨B+M,fun y hy => ?_⟩
    rw [map_mul,MvPolynomial.eval_X]
    exact (scalarHeight_mul ..).trans (add_le_add (hB y hy) (hy i))

variable [IsAlgClosed F]

theorem infinite_small (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] : {x : F | scalarHeight x ≤ scalarHeight (2:F)}.Infinite := by
  choose a ha using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (2:F) (Nat.succ_pos n)
  have hi : Function.Injective a := by
    intro m n h
    have he : (2:F)^(n+1) = (2:F)^(m+1) := by
      calc
        _ = (a m ^ (m+1))^(n+1) := by rw [ha]
        _ = (a n ^ (n+1))^(m+1) := by rw [h,← pow_mul,← pow_mul,mul_comm]
        _ = _ := by rw [ha]
    have hn : (2:ℕ)^(n+1) = (2:ℕ)^(m+1) := by exact_mod_cast he
    exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective hn.symm)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  change scalarHeight (a n) ≤ scalarHeight (2:F)
  rw [← ha n,scalarHeight_pow]
  exact le_mul_of_one_le_left (scalarHeight_nonneg _) (by exact_mod_cast Nat.succ_pos n)

theorem exists_small_eval_ne {p : MvPolynomial I F} (hp : p ≠ 0) :
    ∃ y : I → F, (∀ i, scalarHeight (y i) ≤ scalarHeight (2:F)) ∧
      MvPolynomial.eval y p ≠ 0 := by
  by_contra! h
  apply hp
  refine MvPolynomial.funext_set (fun _ => _) (fun _ => infinite_small F) fun x hx => ?_
  rw [map_zero]
  exact h x fun i => hx i (Set.mem_univ _)

end
end Bogomolov
