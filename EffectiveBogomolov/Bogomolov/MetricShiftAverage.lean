import Bogomolov.MetricAverage

/-! Simultaneous approximation of the zero complex matrix by symmetric
finite averages. Retaining one unshifted term keeps the projective
graph embedding and has arbitrarily small normalized cost. -/

open Module MeasureTheory Set ZSpan
namespace Bogomolov
noncomputable section

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] {Γ : AddSubgroup E}
    (b : Basis ι ℝ E) (hb : Γ = (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    (F : κ → E → ℂ) (hf : ∀ i, Continuous (F i))
    (hp : ∀ i, ∀ y ∈ Γ, ∀ x, F i (y+x) = F i x)

include hb hf hp in
theorem metric_periodic_family_bound : ∃ C : ℝ, ∀ i x, ‖F i x‖ ≤ C := by
  choose c hc using fun i => (fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn (hf i).continuousOn
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C,fun i x => ?_⟩
  have hv : ((ZSpan.floor b x).val : E) ∈ Γ := by rw [hb]; exact (ZSpan.floor b x).property
  have he : F i x = F i (ZSpan.fract b x) := by
    rw [ZSpan.fract_apply,sub_eq_add_neg,add_comm,hp i _ (Γ.neg_mem hv)]
  rw [he]
  exact (hc i _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b x))).trans
    (hC (mem_range_self i))

variable [MeasurableSpace E] [BorelSpace E] [Countable Γ] {S : Set E}
    (hD : IsAddFundamentalDomain Γ S volume) (hS : Bornology.IsBounded S)
    (hV : 0 < volume.real S) (h₀ : ∀ i, (∫ y in S, F i y) = 0) {ε : ℝ}

include hb hf hp hD hS hV h₀

theorem metric_average_complex (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ s : Fin n → E, ∀ i x,
      ‖∑ j, F i (x+s j)‖ ≤ n * ε ∧ ‖∑ j, F i (x-s j)‖ ≤ n * ε := by
  let f (u : κ × Bool) (x : E) := if u.2 then (F u.1 x).re else (F u.1 x).im
  have hi (i : κ) : IntegrableOn (F i) S volume := metric_integrable_bounded (hf i) hS
  have h₁ (u : κ × Bool) : Continuous (f u) := by
    unfold f
    split
    · exact Complex.continuous_re.comp (hf _)
    · exact Complex.continuous_im.comp (hf _)
  have h₂ (u : κ × Bool) : ∀ y ∈ Γ, ∀ x, f u (y+x) = f u x := by
    intro y hy x
    simp only [f,hp _ _ hy]
  have h₃ (u : κ × Bool) : (∫ x in S, f u x) = 0 := by
    unfold f
    split
    · exact (Complex.reCLM.integral_comp_comm (hi _)).trans
        ((congrArg Complex.reCLM (h₀ _)).trans (map_zero _))
    · exact (Complex.imCLM.integral_comp_comm (hi _)).trans
        ((congrArg Complex.imCLM (h₀ _)).trans (map_zero _))
  obtain ⟨n,hn,s,hs⟩ := metric_common_average hD b hb hS hV f h₁ h₂ h₃
    (by positivity : 0 < ε/2) N
  refine ⟨n,hn,s,fun i x => ?_⟩
  have hr := hs (i,true) x
  have hi' := hs (i,false) x
  simp only [f,↓reduceIte,Bool.false_eq_true] at hr hi'
  constructor
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.re_sum,Complex.im_sum]
    exact (add_le_add hr.1 hi'.1).trans_eq (by ring)
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.re_sum,Complex.im_sum]
    exact (add_le_add hr.2 hi'.2).trans_eq (by ring)

theorem metric_average_padded (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → E, ∀ i x,
      ‖F i x + ∑ j, (F i (x+s j) + F i (x-s j))‖ ≤
        (shiftDegree (Fin n):ℝ) * ε := by
  obtain ⟨C,hC⟩ := metric_periodic_family_bound b hb F hf hp
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  obtain ⟨n,hn,s,hs⟩ := metric_average_complex b hb F hf hp hD hS hV h₀
    (by positivity : 0 < ε/2) N
  have h : C ≤ n * ε := ((div_lt_iff₀ he).mp (hN.trans (Nat.cast_lt.mpr hn))).le
  refine ⟨n,Nat.zero_lt_of_lt hn,s,fun i x => ?_⟩
  rw [Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add ((hC i x).trans h)
    ((norm_add_le _ _).trans (add_le_add (hs i x).1 (hs i x).2))).trans ?_)
  unfold shiftDegree
  rw [Fintype.card_fin]
  push_cast
  linarith

end
end Bogomolov
