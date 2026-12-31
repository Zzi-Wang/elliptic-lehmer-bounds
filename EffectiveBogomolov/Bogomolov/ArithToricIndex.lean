import Bogomolov.ArithLinePair

/-! Global Hodge index and its equality case for arithmetic divisors
on the projective line with split support and toric model changes. -/
namespace Bogomolov
open Filter Finset NumberField Module
noncomputable section

variable {I J U V K : Type*} [Field K] [NumberField K]

theorem arith_place_sum (s : Finset I) (u : I → AbsoluteValue K ℝ → ℝ)
    (h : ∀ i, finiteLocalSupport (u i)) :
    placeMean (fun v => ∑ i ∈ s, u i v) = ∑ i ∈ s, placeMean (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeMean]
  | @insert i s hi ih =>
    have hs : finiteLocalSupport (fun v => ∑ j ∈ s, u j v) := by
      have he : ∀ᶠ v : FinitePlace K in cofinite, ∀ j ∈ s, u j v.val = 0 :=
        (eventually_all_finset _).mpr fun j _ => h j
      exact he.mono fun _ hv => sum_eq_zero hv
    simp_rw [sum_insert hi]
    rw [placeMean_add (h i) hs,ih]

theorem arith_place_nonpos {f : AbsoluteValue K ℝ → ℝ} (hs : finiteLocalSupport f)
    (hf : ∀ v, f v ≤ 0) :
    placeMean f ≤ 0 ∧ (placeMean f = 0 ↔
      (∀ v : InfinitePlace K, f v.val = 0) ∧ (∀ v : FinitePlace K, f v.val = 0)) := by
  classical
  let g (v : FinitePlace K) := f v.val
  let S := hs.support.toFinset
  have he : ∑ᶠ v : FinitePlace K, f v.val = ∑ v ∈ S, g v :=
    finsum_eq_sum_of_support_subset g (fun v h => (hs.support.mem_toFinset).mpr h)
  have hfin : ∑ v ∈ S, g v ≤ 0 := sum_nonpos fun _ _ => hf _
  have hinf (v : InfinitePlace K) : (v.mult:ℝ) * f v.val ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (hf _)
  have ha := sum_nonpos (s := univ) (fun v _ => hinf v)
  have hr : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  rw [placeMean,he]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (add_nonpos ha hfin) hr.le,?_⟩
  rw [div_eq_zero_iff,or_iff_left hr.ne']
  constructor
  · intro h0
    have a : (∑ v : InfinitePlace K, (v.mult:ℝ) * f v.val) = 0 := by linarith
    have b : ∑ v ∈ S, g v = 0 := by linarith
    refine ⟨fun v => ?_,fun v => ?_⟩
    · have h := (sum_eq_zero_iff_of_nonpos (fun w _ => hinf w)).mp a v (mem_univ _)
      exact (mul_eq_zero.mp h).resolve_left
        (Nat.cast_ne_zero.mpr InfinitePlace.mult_pos.ne')
    · by_cases hv : v ∈ S
      · exact (sum_eq_zero_iff_of_nonpos (fun _ _ => hf _)).mp b v hv
      · exact Classical.byContradiction fun h => hv ((hs.support.mem_toFinset).mpr h)
  · rintro ⟨h₁,h₂⟩
    simp [g,h₁,h₂]

variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (D : LineDivisor K I J) (E : LineDivisor K U V)

def LineDivisor.horizontalHeight :=
  ∑ i, D.coeff i * normalizedHeight (lineLift (D.point i))

def LineDivisor.height :=
  D.horizontalHeight + placeMean (fun v => (D.metric v).potential 0)

def LineDivisor.inter := placeMean (fun v => D.localPair E v)

omit [Fintype J] [Fintype V] in
theorem LineDivisor.horizontal_formula :
    placeMean (fun v => D.horizontalPair E v) =
      D.degree * E.horizontalHeight + E.degree * D.horizontalHeight := by
  let F (i : I) (l : U) (v : AbsoluteValue K ℝ) :=
    (D.coeff i * E.coeff l) * lineGreen v (E.point l) (D.point i)
  have h (i : I) (l : U) : finiteLocalSupport (F i l) :=
    (lineGreen_support _ _).mul _
  have hs (i : I) : finiteLocalSupport (fun v => ∑ l, F i l v) := by
    have he : ∀ᶠ v : FinitePlace K in cofinite, ∀ l, F i l v.val = 0 :=
      eventually_all.mpr (h i)
    exact he.mono fun _ hv => sum_eq_zero fun _ _ => hv _
  change placeMean (fun v => ∑ i, ∑ l, F i l v) = _
  rw [arith_place_sum _ _ hs]
  simp_rw [fun i => arith_place_sum univ (F i) (h i)]
  simp only [F,placeMean_mul,lineGreen_product,degree,horizontalHeight]
  rw [mul_comm (∑ l, E.coeff l),sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring


theorem LineDivisor.inter_formula :
    D.inter E = D.degree * E.height + E.degree * D.height +
      placeMean (fun v => (D.metric v).pair (E.metric v)) := by
  unfold inter
  simp_rw [D.local_formula E]
  have h := (D.horizontal_support E).add (E.potential_support.mul D.degree)
  have h' := h.add (D.potential_support.mul E.degree)
  rw [placeMean_add h' (D.pair_support E),placeMean_add h (D.potential_support.mul E.degree),
    placeMean_add (D.horizontal_support E) (E.potential_support.mul D.degree),
    D.horizontal_formula E,placeMean_mul,placeMean_mul,height,height]
  ring

theorem LineDivisor.inter_symm : D.inter E = E.inter D := by
  rw [D.inter_formula E,E.inter_formula D,add_comm (D.degree * E.height)]
  simp_rw [fun v => (D.metric v).pair_symm (E.metric v)]

theorem LineDivisor.dirichlet (hd : D.degree = 0) :
    D.inter D = -placeMean (fun v => ∫ x, (deriv (D.metric v).potential x)^2) := by
  rw [D.inter_formula D,hd,zero_mul,add_zero,zero_add]
  simp_rw [RadialMetric.dirichlet,sq]
  simpa only [neg_one_mul] using placeMean_mul
    (fun v => ∫ x, deriv (D.metric v).potential x * deriv (D.metric v).potential x) (-1)

theorem LineDivisor.index (hd : D.degree = 0) : D.inter D ≤ 0 := by
  rw [D.inter_formula D,hd,zero_mul,add_zero,zero_add]
  exact (arith_place_nonpos (D.pair_support D) (fun v => (D.metric v).index)).1

theorem LineDivisor.index_eq (hd : D.degree = 0) :
    D.inter D = 0 ↔
      (∀ v : InfinitePlace K, ∀ x, (D.metric v.val).potential x = (D.metric v.val).potential 0) ∧
      (∀ v : FinitePlace K, ∀ x, (D.metric v.val).potential x = (D.metric v.val).potential 0) := by
  rw [D.inter_formula D,hd,zero_mul,add_zero,zero_add,
    (arith_place_nonpos (D.pair_support D) (fun v => (D.metric v).index)).2]
  simp_rw [RadialMetric.index_eq]

end
end Bogomolov
