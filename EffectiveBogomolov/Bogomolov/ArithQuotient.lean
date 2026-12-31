import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! Finite intersection multiplicities from the quotient by a regular
pair of local equations. The arguments allow arbitrary commutative rings. -/
namespace Bogomolov
open Ideal
noncomputable section
variable {R : Type*} [CommRing R]

/-- Cardinality of the quotient by the two equations. -/
def cutCard (f g : R) : ℕ := Nat.card (R ⧸ (Ideal.span {f} ⊔ Ideal.span {g}))

def cutLog (f g : R) : ℝ := Real.log (cutCard f g : ℝ)

theorem cutCard_comm (f g : R) : cutCard f g = cutCard g f := by
  unfold cutCard
  rw [sup_comm]

theorem cutLog_comm (f g : R) : cutLog f g = cutLog g f := by
  rw [cutLog,cutLog,cutCard_comm]

theorem cutLog_nonneg (f g : R) : 0 ≤ cutLog f g :=
  Real.log_natCast_nonneg _

theorem cutLog_pos {f g : R} (h : 1 < cutCard f g) : 0 < cutLog f g :=
  Real.log_pos (by exact_mod_cast h)

theorem cutCard_fin {f g : R} :
    0 < cutCard f g ↔ Finite (R ⧸ (Ideal.span {f} ⊔ Ideal.span {g})) :=
  Nat.card_pos_iff.trans (and_iff_right inferInstance)

theorem cutCard_quot (f g : R) :
    cutCard f g = Nat.card ((R ⧸ Ideal.span {f}) ⧸ Ideal.span
      {Ideal.Quotient.mk (Ideal.span {f}) g}) := by
  have e := Nat.card_congr (DoubleQuot.quotQuotEquivQuotSup
    (Ideal.span {f}) (Ideal.span {g})).toEquiv
  rw [Ideal.map_span,Set.image_singleton] at e
  exact e.symm

theorem principal_card_mul {f : R} (h : IsLeftRegular f) (g : R) :
    Nat.card (R ⧸ Ideal.span {f*g}) =
      Nat.card (R ⧸ Ideal.span {f}) * Nat.card (R ⧸ Ideal.span {g}) := by
  let Q (a : R) := R ⧸ Ideal.span {a}
  let π (a : R) : R →+* Q a := Ideal.Quotient.mk _
  choose x hx using (show ∀ a (b : Q a), ∃ c, π a c = b from
    fun a _ => Ideal.Quotient.mk_surjective _)
  have he (a b c : R) : π a b = π a c ↔ a ∣ b-c :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  let φ (u : Q f × Q g) := π (f*g) (x f u.1 + f * x g u.2)
  have hi : Function.Injective φ := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h₁
    change π (f*g) (x f a + f*x g b) = π (f*g) (x f c + f*x g d) at h₁
    obtain ⟨z,hz⟩ := (he ..).mp h₁
    have ha : a = c := by
      have h' : π f (x f a) = π f (x f c) := by
        apply (he ..).mpr
        refine ⟨g*z-x g b+x g d,?_⟩
        linear_combination hz
      rwa [hx,hx] at h'
    subst c
    have hb : π g (x g b) = π g (x g d) := by
      apply (he ..).mpr
      refine ⟨z,h ?_⟩
      change f*(x g b-x g d) = f*(g*z)
      linear_combination hz
    rw [hx,hx] at hb
    exact Prod.ext rfl hb
  have hs : Function.Surjective φ := by
    intro c
    let z := x (f*g) c
    let a := π f z
    obtain ⟨y,hy⟩ := (he f z (x f a)).mp (hx f a).symm
    refine ⟨(a,π g y),?_⟩
    change π (f*g) (x f a+f*x g (π g y)) = c
    refine Eq.trans ((he (f*g) _ z).mpr ?_) (hx _ _)
    obtain ⟨u,hu⟩ := (he g (x g (π g y)) y).mp (hx g _)
    refine ⟨u,?_⟩
    linear_combination f * hu - hy
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective φ ⟨hi,hs⟩)).symm

theorem cutCard_mul {f g : R}
    (h : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) g)) (k : R) :
    cutCard f (g*k) = cutCard f g * cutCard f k := by
  simp only [cutCard_quot,map_mul,principal_card_mul h]

theorem cutLog_mul {f g k : R}
    (h : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) g))
    (hg : 0 < cutCard f g) (hk : 0 < cutCard f k) :
    cutLog f (g*k) = cutLog f g + cutLog f k := by
  unfold cutLog
  rw [cutCard_mul h,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]


theorem cutCard_one (f : R) : cutCard f 1 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨Ideal.Quotient.subsingleton_iff.mpr (by
    rw [Ideal.span_singleton_eq_top.mpr isUnit_one,sup_top_eq]),inferInstance⟩

theorem cutLog_unit_mul (f g : R) {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    cutLog (a*f) (b*g) = cutLog f g := by
  unfold cutLog cutCard
  rw [Ideal.span_singleton_mul_left_unit ha,Ideal.span_singleton_mul_left_unit hb]

theorem cutLog_positive_iff {f g : R} (hf : 0 < cutCard f g) :
    0 < cutLog f g ↔ Ideal.span {f} ⊔ Ideal.span {g} ≠ ⊤ := by
  rw [cutLog,Real.log_pos_iff (by positivity),Nat.one_lt_cast]
  have he : cutCard f g = 1 ↔ Ideal.span {f} ⊔ Ideal.span {g} = ⊤ := by
    rw [cutCard,Nat.card_eq_one_iff_unique,Ideal.Quotient.subsingleton_iff]
    exact and_iff_left inferInstance
  rw [Ne,← he]
  omega

theorem cutCard_pow {f g : R}
    (h : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) g)) (n : ℕ) :
    cutCard f (g^n) = (cutCard f g)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,cutCard_one]
  | succ n ih => rw [pow_succ',cutCard_mul h,ih,pow_succ']

theorem cutCard_prod {I : Type*} (f : R) (g : I → R) (s : Finset I)
    (h : ∀ i ∈ s, IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) (g i))) :
    cutCard f (∏ i ∈ s, g i) = ∏ i ∈ s, cutCard f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,cutCard_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,
      cutCard_mul (h a (Finset.mem_insert_self _ _)),ih]
    exact fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem cutLog_prod_powers {I : Type*} (f : R) (g : I → R) (m : I → ℕ) (s : Finset I)
    (h : ∀ i ∈ s, IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) (g i)))
    (hf : ∀ i ∈ s, 0 < cutCard f (g i)) :
    cutLog f (∏ i ∈ s, (g i)^(m i)) = ∑ i ∈ s, (m i:ℝ) * cutLog f (g i) := by
  unfold cutLog
  have h' (i) (hi : i ∈ s) :
      IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) ((g i)^(m i))) := by
    rw [map_pow]
    exact (h i hi).pow _
  rw [cutCard_prod _ _ _ h',Finset.prod_congr rfl
    (fun i hi => cutCard_pow (h i hi) (m i)),Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod (fun i hi => pow_ne_zero _ (by exact_mod_cast (hf i hi).ne'))]
  simp_rw [Real.log_pow]

theorem cutLog_prod_primes {I : Type*} {f : R} (g : I → R) (m : I → ℕ) (s : Finset I)
    (hp : (Ideal.span {f}).IsPrime) (hd : ∀ i ∈ s, ¬ f ∣ g i)
    (hf : ∀ i ∈ s, 0 < cutCard f (g i)) :
    cutLog f (∏ i ∈ s, (g i)^(m i)) = ∑ i ∈ s, (m i:ℝ) * cutLog f (g i) := by
  apply cutLog_prod_powers _ _ _ _ _ hf
  intro i hi
  have h : Ideal.Quotient.mk (Ideal.span {f}) (g i) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact hd i hi
  exact fun _ _ he => mul_left_cancel₀ h he

end
end Bogomolov
