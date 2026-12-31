import Bogomolov.SectionPowers
import Bogomolov.Biforms

/-! Ordered tensor coefficients for powers of sections with unit
sup norm. There is no loss of a factorial in the coefficient bound. -/
namespace Bogomolov
open MvPolynomial Filter
noncomputable section
variable {I A : Type*} [Fintype I] {d : ℕ}

theorem coeffMass_ordered (p : MvPolynomial I ℂ) (hp : p.IsHomogeneous d) :
    ∃ c : (Fin d → I) → ℂ, (∑ i, ‖c i‖) ≤ coeffMass p ∧
      ∀ y : I → ℂ, eval y p = ∑ i, c i * veronese d y i := by
  classical
  have he (m : p.support) : ∑ i, m.val i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun h => mem_support_iff.mp m.property (hp.coeff_eq_zero h)
  choose u hu using fun m : p.support => ordered_multiset (F := ℂ) m.val (he m)
  let c (i : Fin d → I) := ∑ m : p.support, if u m = i then p.coeff m.val else 0
  refine ⟨c,?_,fun y => ?_⟩
  · unfold c
    refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
    rw [Finset.sum_comm,coeffMass]
    conv_rhs => rw [← Finset.sum_attach]
    refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
    simp [apply_ite norm]
  · conv_lhs => rw [p.as_sum,map_sum,← Finset.sum_attach]
    unfold c
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),hu]
    simp [ite_mul]

theorem section_tensor_bound (P : A → I → ℂ) (hc : projectivelyClosed P)
    (s : MvPolynomial I ℂ) (hs : s.IsHomogeneous d)
    (h : ∀ x, ‖eval (P x) s‖ ≤ coordNorm complexValue (P x)^d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ c : (Fin (d*k) → I) → ℂ,
      (∑ i, ‖c i‖) ≤ Real.exp (ε*k) ∧
      ∀ x, (eval (P x) s)^k = ∑ i, c i * veronese (d*k) (P x) i := by
  rcases isEmpty_or_nonempty A with hA | hA
  · refine Eventually.of_forall fun k => ⟨0,?_,fun x => isEmptyElim x⟩
    simpa using (Real.exp_pos (ε*k)).le
  filter_upwards [section_powers_small P s hc hs h hε] with k hk
  obtain ⟨p,hp,hp',he⟩ := hk
  obtain ⟨c,hc',hc''⟩ := coeffMass_ordered p hp
  exact ⟨c,hc'.trans hp'.le,fun x => (he x).symm.trans (hc'' _)⟩

end
end Bogomolov

