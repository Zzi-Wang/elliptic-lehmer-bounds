import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous certificates on a projective locus, from the Nullstellensatz.
The locus is presented by representatives, with no choice of normalizing chart. -/
open MvPolynomial
namespace Bogomolov
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {I J F T : Type*} [Field F]

def equations (p : T → I → F) : Set (MvPolynomial I F) :=
  {f | (∃ n, f.IsHomogeneous n) ∧ ∀ x, eval (p x) f = 0}

def projectivelyClosed (p : T → I → F) : Prop :=
  ∀ z : I → F, z ≠ 0 → (∀ f ∈ equations p, eval z f = 0) →
    ∃ x : T, ∃ c : F, c ≠ 0 ∧ z = c • p x

private theorem coeff_mul {a b : MvPolynomial I F} {m d : ℕ} (hb : b.IsHomogeneous d) :
    homogeneousComponent (m+d) (a*b) = homogeneousComponent m a * b := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule I F)
    (i := m) (j := d) (a := a) (b := b) hb

variable [Fintype I] [Fintype J] [IsAlgClosed F]

theorem homogeneous_certificate {p : T → I → F} (hclosed : projectivelyClosed p)
    {d : ℕ} (f : J → MvPolynomial I F) (hf : ∀ j, (f j).IsHomogeneous d)
    (hnz : ∀ x, (fun j => eval (p x) (f j)) ≠ 0) :
    ∃ (m : ℕ) (q : I × J → MvPolynomial I F),
      (∀ a, (q a).IsHomogeneous m) ∧
      ∀ x k, ∑ j, eval (p x) (q (k,j)) * eval (p x) (f j) = (p x k)^(m+d) := by
  classical
  let U := Ideal.span (equations p)
  let V := Ideal.span (Set.range f)
  have hU : U.IsHomogeneous (homogeneousSubmodule I F) :=
    Ideal.homogeneous_span _ _ fun _ h => h.1
  have hvan (x : T) (a : MvPolynomial I F) (ha : a ∈ U) : eval (p x) a = 0 := by
    have hs : U ≤ RingHom.ker (eval (p x)) :=
      Ideal.span_le.mpr fun _ h => h.2 x
    exact hs ha
  have hr (k : I) : X k ∈ (U ⊔ V).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F), mem_vanishingIdeal_iff]
    intro z hz
    have he (u) (hu : u ∈ U ⊔ V) : eval z u = 0 := by
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hz u hu
    by_cases h : z = 0
    · simp [h]
    obtain ⟨x,c,hc,rfl⟩ := hclosed z h fun u hu =>
      he u ((le_sup_left : U ≤ U ⊔ V) (Ideal.subset_span hu))
    exfalso
    apply hnz x
    funext j
    have hj := he (f j) ((le_sup_right : V ≤ U ⊔ V)
      (Ideal.subset_span (Set.mem_range_self j)))
    rw [(hf j).eval_smul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ hc)
  choose n hn using fun k => Ideal.mem_radical_iff.mp (hr k)
  let m := Finset.univ.sup n
  have hm (k : I) : X k ^ (m+d) ∈ U ⊔ V :=
    (U ⊔ V).pow_mem_of_pow_mem (hn k)
      ((Finset.le_sup (f := n) (Finset.mem_univ k)).trans (Nat.le_add_right m d))
  have repr (k : I) : ∃ a ∈ U, ∃ b : J → MvPolynomial I F,
      a + (∑ j, b j * f j) = X k ^ (m+d) := by
    obtain ⟨a,ha,v,hv,h⟩ := Submodule.mem_sup.mp (hm k)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
    exact ⟨a,ha,b,h⟩
  choose a ha b h using repr
  refine ⟨m, fun u => homogeneousComponent m (b u.1 u.2),
    fun _ => homogeneousComponent_isHomogeneous .., fun x k => ?_⟩
  have hk := congrArg (homogeneousComponent (m+d)) (h k)
  rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow k _)] at hk
  simp_rw [coeff_mul (hf _)] at hk
  have hv := hvan x _ (homogeneousComponent_mem_of_mem hU (ha k) (m+d))
  have hx := congrArg (eval (p x)) hk
  simpa only [map_add, map_sum, map_mul, map_pow, eval_X, hv, zero_add] using hx

end
end Bogomolov
