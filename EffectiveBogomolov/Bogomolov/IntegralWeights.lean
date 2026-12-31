import Bogomolov.HorizontalSpectrum
import Mathlib.Algebra.Order.Floor.Ring

/-! Simultaneously clear both endomorphism denominators. All five
coefficients are positive integers. The extra two ample terms have
relative size tending to zero. -/
namespace Bogomolov
open Filter Topology
noncomputable section

def positiveRound (a : ℝ) (n : ℕ) := ⌊a*((n:ℝ)+1)⌋₊ + 1

theorem positiveRound_pos (a : ℝ) (n : ℕ) : 0 < positiveRound a n :=
  Nat.succ_pos _

theorem positiveRound_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => (positiveRound a n:ℝ) / ((n:ℝ)+1)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
  · intro n
    dsimp only
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1),positiveRound,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · intro n
    dsimp only
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1),add_mul,div_mul_cancel₀ _ (by positivity),
      positiveRound,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl

structure WeightLimits (x y : ℕ → ℝ) (α γ z : ℝ) (W : ℕ → SquareWeights)
    (s : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < s n
  scale : Tendsto s atTop atTop
  left : Tendsto (fun n => (W n).a*x n/s n) atTop (𝓝 α)
  right : Tendsto (fun n => (W n).b*y n/s n) atTop (𝓝 γ)
  correction : Tendsto (fun n => (W n).p/s n) atTop (𝓝 z)
  lower : Tendsto (fun n => (W n).q/s n) atTop (𝓝 0)
  last : Tendsto (fun n => (W n).l/s n) atTop (𝓝 0)

theorem WeightLimits.total {x y : ℕ → ℝ} {α γ z : ℝ} {W : ℕ → SquareWeights} {s : ℕ → ℝ}
    (h : WeightLimits x y α γ z W s) :
    Tendsto (fun n => (W n).total/s n) atTop (𝓝 z) := by
  simpa only [SquareWeights.total,Nat.cast_add,add_div,add_zero] using
    (h.correction.add h.lower).add h.last

def integralSquareWeights (x y : ℕ → ℕ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (α γ z : ℝ) (n : ℕ) : SquareWeights where
  a := positiveRound α n * y n
  b := positiveRound γ n * x n
  p := positiveRound z n * x n * y n
  q := x n*y n
  l := x n*y n
  ha := Nat.mul_pos (positiveRound_pos _ _) (hy n)
  hb := Nat.mul_pos (positiveRound_pos _ _) (hx n)
  hp := Nat.mul_pos (Nat.mul_pos (positiveRound_pos _ _) (hx n)) (hy n)
  hq := Nat.mul_pos (hx n) (hy n)
  hl := Nat.mul_pos (hx n) (hy n)

theorem integral_weight_limits {x y : ℕ → ℕ} (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    {α γ z : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hz : 0 ≤ z) :
    WeightLimits (fun n => x n) (fun n => y n) α γ z
      (integralSquareWeights x y hx hy α γ z)
      (fun n => ((n:ℝ)+1)*x n*y n) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n => (x n:ℝ)*y n / (((n:ℝ)+1)*x n*y n)) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).congr' (Eventually.of_forall ?_)
    intro n
    have h₁ := hx n
    have h₂ := hy n
    dsimp only
    field_simp
  constructor
  · intro n
    have h₁ := hx n
    have h₂ := hy n
    positivity
  · apply tendsto_atTop_mono _ ht
    intro n
    have h₁ : (1:ℝ) ≤ x n := by exact_mod_cast hx n
    have h₂ : (1:ℝ) ≤ y n := by exact_mod_cast hy n
    exact (le_mul_of_one_le_right (by positivity) h₁).trans
      (le_mul_of_one_le_right (by positivity) h₂)
  · refine (positiveRound_limit hα).congr' (Eventually.of_forall fun n => ?_)
    have h₁ := hx n
    have h₂ := hy n
    simp only [integralSquareWeights,Nat.cast_mul]
    field_simp
  · refine (positiveRound_limit hγ).congr' (Eventually.of_forall fun n => ?_)
    have h₁ := hx n
    have h₂ := hy n
    simp only [integralSquareWeights,Nat.cast_mul]
    field_simp
  · refine (positiveRound_limit hz).congr' (Eventually.of_forall fun n => ?_)
    have h₁ := hx n
    have h₂ := hy n
    simp only [integralSquareWeights,Nat.cast_mul]
    field_simp
  · simpa only [integralSquareWeights,Nat.cast_mul] using hs
  · simpa only [integralSquareWeights,Nat.cast_mul] using hs

end
end Bogomolov

