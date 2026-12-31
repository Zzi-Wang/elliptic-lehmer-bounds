import Bogomolov.MetricFlatten

/-! Uniform finite averages of translates of continuous functions
with mean zero. The same list works for all entries in a finite
family and for both signs of each translation. -/

open MeasureTheory Real Set Module
namespace Bogomolov
noncomputable section
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : AddSubgroup E} {f g : E → ℝ} {n : ℕ} {ε : ℝ}

theorem ShiftConstant.oscillation {s : Fin n → E} (hs : ShiftConstant s g)
    (he : ∀ y, |g y - f y| < ε/2) {r : ℝ} (hr : r = 1 ∨ r = -1) (x y : E) :
    |(∑ i, f (x + r • s i)) - ∑ i, f (y + r • s i)| ≤ (n:ℝ) * ε := by
  have h (z : E) : |(∑ i, g (z + r • s i)) - ∑ i, f (z + r • s i)| ≤
      (n:ℝ) * (ε/2) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he (z+r • s i)).le)
  have hx := h x
  rw [hs r hr x y,abs_sub_comm] at hx
  exact (abs_sub_le _ (∑ i, g (y+r • s i)) _).trans ((add_le_add hx (h y)).trans_eq
    (by ring))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E}

theorem metric_zero_oscillation (hS : Bornology.IsBounded S) (hV : 0 < volume.real S)
    (hf : Continuous f) (h₀ : (∫ y in S, f y) = 0)
    (he : ∀ x y, |f x - f y| ≤ ε) (x : E) : |f x| ≤ ε := by
  have hfi : IntegrableOn f S volume := metric_integrable_bounded hf hS
  have hc : IntegrableOn (fun _ : E => f x) S volume :=
    integrableOn_const hS.measure_lt_top.ne
  have := cell_finite hV
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict S)
    (f := fun y => f x - f y) (C := ε)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact he x y)
  rw [integral_sub hc hfi,h₀,sub_zero,setIntegral_const,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_pos hV,mul_comm] at h
  exact le_of_mul_le_mul_right
    (show |f x| * volume.real S ≤ ε * volume.real S by simpa [Measure.real] using h) hV

variable [Countable Γ] (hD : IsAddFundamentalDomain Γ S volume)

include hD in
theorem metric_sum_zero (hS : Bornology.IsBounded S) (hf : Continuous f)
    (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x) (h₀ : (∫ y in S, f y) = 0) (s : Fin n → E) :
    (∫ y in S, ∑ i, f (y + s i)) = 0 := by
  have hi (i : Fin n) : IntegrableOn (fun y => f (y + s i)) S volume :=
    metric_integrable_bounded (hf.comp (continuous_id.add continuous_const)) hS
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := hD.setIntegral_eq (hD.vadd_of_comm (s i)) (f := f) (fun u => hp u.val u.property)
  have he := h.trans ((measurePreserving_add_left volume (s i)).setIntegral_image_emb
    (measurableEmbedding_addLeft (s i)) f S)
  simp_rw [add_comm _ (s i)]
  exact he.symm.trans h₀

variable [Fintype ι] [Fintype κ]

include hD in
theorem metric_common_average (b : Basis ι ℝ E)
    (hb : Γ = (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    (hS : Bornology.IsBounded S) (hV : 0 < volume.real S)
    (F : κ → E → ℝ) (hf : ∀ i, Continuous (F i))
    (hp : ∀ i, ∀ y ∈ Γ, ∀ x, F i (y+x) = F i x)
    (h₀ : ∀ i, (∫ y in S, F i y) = 0) (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ s : Fin n → E, ∀ i x,
      |∑ j, F i (x+s j)| ≤ n * ε ∧ |∑ j, F i (x-s j)| ≤ n * ε := by
  choose G hG ha using fun i =>
    periodic_approx b hb (hf i) (hp i) (by positivity : 0 < ε/2)
  obtain ⟨n,hn,s,hs⟩ := common_shift_constant hG N
  refine ⟨n,hn,s,fun i x => ?_⟩
  have h (r : ℝ) (hr : r = 1 ∨ r = -1) : |∑ j, F i (x+r • s j)| ≤ n * ε :=
    metric_zero_oscillation hS hV
      (continuous_finsetSum _ fun _ _ => (hf i).comp (continuous_id.add continuous_const))
      (metric_sum_zero hD hS (hf i) (hp i) (h₀ i) (fun j => r • s j))
      ((hs i).oscillation (ha i) hr) x
  exact ⟨by simpa using h 1 (.inl rfl),
    by simpa [sub_eq_add_neg,neg_smul] using h (-1) (.inr rfl)⟩

end
end Bogomolov
