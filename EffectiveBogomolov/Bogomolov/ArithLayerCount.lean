import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite layer integration for two lists of real slopes. Strict
thresholds on the left and weak ones on the right allow the use of
suprema that are not attained. -/
namespace Bogomolov
open MeasureTheory Finset
noncomputable section

def strictLevels (x : ℕ → ℝ) (r : ℕ) (t : ℝ) :=
  ((range r).filter fun i => t < x i).card

def weakLevels (x : ℕ → ℝ) (r : ℕ) (t : ℝ) :=
  ((range r).filter fun i => t ≤ x i).card

theorem arith_layer_count {r s : ℕ} (x y : ℕ → ℝ) {A B E H : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hx : ∀ i < r, x i ≤ H) (hy : ∀ j < s, 0 ≤ y j)
    (h : ∀ t > 0, A * strictLevels x r t ≤ B * weakLevels y s t + E) :
    A*(∑ i ∈ range r, x i) ≤ B*(∑ j ∈ range s, y j) + E*H := by
  let f (i : ℕ) := (Set.Ioo 0 (x i)).indicator (1 : ℝ → ℝ)
  let g (j : ℕ) := (Set.Ioc 0 (y j)).indicator (1 : ℝ → ℝ)
  let w := (Set.Ioo 0 H).indicator (1 : ℝ → ℝ)
  have hf (i : ℕ) : Integrable (f i) volume :=
    (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_Ioo];finiteness)).integrable_indicator
      measurableSet_Ioo
  have hg (i : ℕ) : Integrable (g i) volume :=
    (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_Ioc];finiteness)).integrable_indicator
      measurableSet_Ioc
  have hw : Integrable w volume :=
    (integrableOn_const (C := (1:ℝ)) (by rw [Real.volume_Ioo];finiteness)).integrable_indicator
      measurableSet_Ioo
  have he (t : ℝ) :
      A * (∑ i ∈ range r, f i t) ≤ B * (∑ j ∈ range s, g j t) + E * w t := by
    by_cases ht : t ∈ Set.Ioo 0 H
    · have ht₀ : 0 < t := ht.1
      have htw : w t = 1 := Set.indicator_of_mem ht _
      rw [htw,mul_one]
      simp only [f,g,Set.indicator,Set.mem_Ioo,Set.mem_Ioc,ht₀,true_and,Pi.one_apply,sum_boole]
      exact h t ht₀
    · have h₁ (i) (hi : i ∈ range r) : f i t = 0 :=
        Set.indicator_of_notMem (fun h' : t ∈ Set.Ioo 0 (x i) => ht ⟨h'.1,h'.2.trans_le (hx i (mem_range.mp hi))⟩) _
      have hw' : w t = 0 := Set.indicator_of_notMem ht _
      rw [sum_eq_zero h₁,mul_zero,hw',mul_zero,add_zero]
      exact mul_nonneg hB (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have h₁ := (integrable_finsetSum (range r) fun i _ => hf i).const_mul A
  have h₂ := (integrable_finsetSum (range s) fun j _ => hg j).const_mul B
  have hl := integral_mono h₁ (h₂.add (hw.const_mul E)) he
  simp only [Pi.add_apply] at hl
  rw [integral_add h₂ (hw.const_mul E),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_finsetSum _ (fun i _ => hf i),
    integral_finsetSum _ (fun j _ => hg j)] at hl
  simp only [f,g,w,integral_indicator_one measurableSet_Ioo,integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioo,Real.volume_real_Ioc,sub_zero,max_eq_left hH] at hl
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range r) fun i _ => le_max_left (x i) 0) hA).trans
  refine hl.trans_eq ?_
  rw [sum_congr rfl (fun j hj => max_eq_left (hy j (mem_range.mp hj)))]

end
end Bogomolov
