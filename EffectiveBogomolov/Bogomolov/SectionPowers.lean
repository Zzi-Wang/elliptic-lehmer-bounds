import Bogomolov.CoefficientMass
import Bogomolov.CharacterPowers
import Bogomolov.Locus
import Bogomolov.MetricJensen

/-! A section of sup norm at most one over a complex projective
locus has lifts of its powers with subexponential coefficient mass. -/
namespace Bogomolov
open MvPolynomial Filter Set
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I A : Type*} [Fintype I] (P : A → I → ℂ) {d : ℕ}
    (s : MvPolynomial I ℂ)

omit [Fintype I] in
theorem section_on_polydisc [Nonempty A] (hc : projectivelyClosed P)
    (hs : s.IsHomogeneous d) (h : ∀ x, ‖eval (P x) s‖ ≤ coordNorm complexValue (P x)^d)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hv : ∀ p ∈ locusIdeal P univ, eval z p = 0) :
    ‖eval z s‖ ≤ 1 := by
  have hr : ∃ (x : A) (c : ℂ), z = c • P x := by
    by_cases he : z = 0
    · exact ⟨Classical.arbitrary _,0,he.trans (zero_smul _ _).symm⟩
    obtain ⟨x,c,_,h'⟩ := hc z he (fun p hp =>
      hv p (Ideal.subset_span ⟨hp.1,fun y => hp.2 y.val⟩))
    exact ⟨x,c,h'⟩
  have hb : coordNorm complexValue z ≤ 1 := coordNorm_le _ zero_le_one hz
  obtain ⟨x,c,rfl⟩ := hr
  rw [hs.eval_smul,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (h x) (by positivity : 0 ≤ ‖c‖^d)).trans ?_
  rw [← mul_pow]
  rw [coordNorm_scale] at hb
  exact pow_le_one₀ (mul_nonneg (norm_nonneg _) (coordNorm_nonneg _ _)) hb

omit [Fintype I] in
theorem section_powers_small [Nonempty A] (hc : projectivelyClosed P)
    (hs : s.IsHomogeneous d) (h : ∀ x, ‖eval (P x) s‖ ≤ coordNorm complexValue (P x)^d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ q : MvPolynomial I ℂ, q.IsHomogeneous (d*k) ∧
      coeffMass q < Real.exp (ε*k) ∧ ∀ x, eval (P x) q = (eval (P x) s)^k := by
  let _ := coefficientRing I
  let _ := coefficientAlgebra I
  have hχ (f : MvPolynomial I ℂ →ₐ[ℂ] ℂ) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)
      (h₀ : ∀ a ∈ locusIdeal P univ, f a = 0) : ‖f s‖ ≤ 1 := by
    let z := fun i => f (X i)
    have he (a : MvPolynomial I ℂ) : f a = eval z a := by
      conv_lhs => rw [aeval_unique f]
      exact congrFun (aeval_eq_eval z) a
    rw [he]
    apply section_on_polydisc P s hc hs h z
    · intro i
      refine (hf (X i)).trans ?_
      change coeffMass (monomial (Finsupp.single i 1) (1:ℂ)) ≤ 1
      rw [coeffMass_monomial,norm_one]
    · exact fun a ha => (he a).symm.trans (h₀ a ha)
  filter_upwards [quotient_representative_small (locusIdeal P univ) s hχ hε] with k hk
  obtain ⟨q,he,hq⟩ := hk
  refine ⟨homogeneousComponent (d*k) q,homogeneousComponent_isHomogeneous _ _,
    (coeffMass_component q _).trans_lt hq,fun x => ?_⟩
  have hz := homogeneousComponent_mem_of_mem (locus_homogeneous P univ) he (d*k)
  rw [map_sub,homogeneousComponent_of_mem (m := d*k)
    (show s^k ∈ homogeneousSubmodule I ℂ (d*k) from hs.pow k),ite_eq_left rfl] at hz
  have hv := locus_eval P hz (mem_univ x)
  rwa [map_sub,map_pow,sub_eq_zero] at hv

end
end Bogomolov

