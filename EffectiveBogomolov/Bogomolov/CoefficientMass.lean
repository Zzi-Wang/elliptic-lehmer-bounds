import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
import Mathlib.Analysis.Complex.Basic

/-! The coefficient one-norm on complex polynomials. Its completion
can be used without choosing coordinates on the projective variety. -/
namespace Bogomolov
open MvPolynomial
noncomputable section
variable {I : Type*}

def coeffMass (p : MvPolynomial I ℂ) : ℝ := ∑ a ∈ p.support, ‖p.coeff a‖

theorem coeffMass_over (p : MvPolynomial I ℂ) {s : Finset (I →₀ ℕ)} (hs : p.support ⊆ s) :
    coeffMass p = ∑ a ∈ s, ‖p.coeff a‖ := by
  exact Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha,norm_zero]

theorem coeffMass_add (p q : MvPolynomial I ℂ) :
    coeffMass (p+q) ≤ coeffMass p + coeffMass q := by
  classical
  rw [coeffMass_over _ support_add,
    coeffMass_over p (Finset.subset_union_left (s₂ := q.support)),
    coeffMass_over q (Finset.subset_union_right (s₁ := p.support)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using norm_add_le (p.coeff a) (q.coeff a)

theorem coeffMass_smul (a : ℂ) (p : MvPolynomial I ℂ) :
    coeffMass (a • p) = ‖a‖ * coeffMass p := by
  rw [coeffMass_over _ support_smul,coeffMass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem coeffMass_zero : coeffMass (0 : MvPolynomial I ℂ) = 0 := by simp [coeffMass]

theorem coeffMass_monomial (m : I →₀ ℕ) (c : ℂ) : coeffMass (monomial m c) = ‖c‖ := by
  classical
  rw [coeffMass_over _ support_monomial_subset,Finset.sum_singleton,coeff_monomial,ite_eq_left rfl]

theorem coeffMass_sum {J : Type*} (s : Finset J) (p : J → MvPolynomial I ℂ) :
    coeffMass (∑ j ∈ s, p j) ≤ ∑ j ∈ s, coeffMass (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (coeffMass_add _ _).trans (add_le_add le_rfl ih)

theorem coeffMass_mul (p q : MvPolynomial I ℂ) :
    coeffMass (p*q) ≤ coeffMass p * coeffMass q := by
  classical
  conv_lhs => rw [p.as_sum,q.as_sum,Finset.sum_mul]
  conv_rhs => unfold coeffMass
  rw [Finset.sum_mul]
  refine (coeffMass_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (coeffMass_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial,coeffMass_monomial,norm_mul]

theorem coeffMass_component (p : MvPolynomial I ℂ) (d : ℕ) :
    coeffMass (homogeneousComponent d p) ≤ coeffMass p := by
  classical
  rw [coeffMass_over _ (show (homogeneousComponent d p).support ⊆ p.support by
    rw [support_homogeneousComponent];exact Finset.filter_subset _ _)]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_homogeneousComponent]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

def coefficientNorm (I : Type*) : AlgebraNorm ℂ (MvPolynomial I ℂ) where
  toFun := coeffMass
  map_zero' := coeffMass_zero
  add_le' := coeffMass_add
  smul' := coeffMass_smul
  mul_le' := coeffMass_mul
  neg' p := by simpa using coeffMass_smul (-1) p
  eq_zero_of_map_eq_zero' p h := by
    ext m
    by_cases hm : m ∈ p.support
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => norm_nonneg (p.coeff a))).mp h m hm
      exact (norm_eq_zero.mp hz)
    · exact (notMem_support_iff.mp hm)

abbrev coefficientRing (I : Type*) : NormedCommRing (MvPolynomial I ℂ) :=
  { (coefficientNorm I).toRingNorm.toNormedRing, (inferInstance : CommRing (MvPolynomial I ℂ)) with }

abbrev coefficientAlgebra (I : Type*) :
    let _ := coefficientRing I
    NormedAlgebra ℂ (MvPolynomial I ℂ) :=
  let _ := coefficientRing I
  { (inferInstance : Algebra ℂ (MvPolynomial I ℂ)) with
    norm_smul_le := fun a p => (coeffMass_smul a p).le }

end
end Bogomolov

