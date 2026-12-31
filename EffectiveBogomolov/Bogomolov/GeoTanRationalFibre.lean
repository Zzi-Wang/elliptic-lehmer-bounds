import Bogomolov.GeoTanGermLocus

/-! Specialization of a projective solution and of its products with
a fixed vector. Normalization of one coordinate ensures a nonzero
specialization. The ambient extension need not be algebraic. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I J L G : Type*} [Field L] [Field G] [IsAlgClosed L] (τ : L →+* G)

theorem geo_projective_specialize [Finite I] {v : I → G} (hv : v ≠ 0) :
    ∃ w : I → L, w ≠ 0 ∧ ∀ (n : ℕ) (f : MvPolynomial I L), f.IsHomogeneous n →
      eval v (MvPolynomial.map τ f) = 0 → eval w f = 0 := by
  classical
  let _ := τ.toAlgebra
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let v' := (v i)⁻¹ • v
  have hv' : v' i = 1 := inv_mul_cancel₀ hi
  let t := (finite_range v').toFinset
  let R := Algebra.adjoin L (t : Set G)
  have _ : Algebra.FiniteType L R :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  let z : I → R := fun j =>
    ⟨v' j,Algebra.subset_adjoin ((finite_range v').mem_toFinset.mpr (mem_range_self _))⟩
  obtain ⟨φ⟩ := geo_specialization (F := L) R
  refine ⟨φ ∘ z,Function.ne_iff.mpr ⟨i,?_⟩,fun n f hf he => ?_⟩
  · rw [Function.comp_apply,show z i = 1 from Subtype.ext hv',map_one]
    exact one_ne_zero
  · have h₁ : R.val (aeval z f) = 0 := by
      rw [comp_aeval_apply,aeval_def,eval₂_eq_eval_map]
      change eval v' (MvPolynomial.map τ f) = 0
      unfold v'
      rw [(hf.map _).eval_smul,he,mul_zero]
    have h₂ : aeval z f = 0 := Subtype.ext h₁
    rw [← aeval_eq_eval]
    exact (comp_aeval_apply z φ f).symm.trans (by rw [h₂,map_zero])

omit [IsAlgClosed L] in
theorem geo_segre_eval (a : J → L) (x : I → G) (p : MvPolynomial (J × I) L) :
    eval x (MvPolynomial.map τ (aeval (fun k => C (a k.1) * X k.2) p)) =
      eval (fun k => τ (a k.1) * x k.2) (MvPolynomial.map τ p) := by
  let _ := τ.toAlgebra
  rw [← eval₂_eq_eval_map,← eval₂_eq_eval_map]
  change aeval x (aeval (fun k => C (a k.1) * X k.2) p) =
    aeval (fun k => τ (a k.1) * x k.2) p
  rw [comp_aeval_apply]
  simp only [map_mul,aeval_C,aeval_X]
  rfl

omit [IsAlgClosed L] in
theorem geo_specialize_segre {v : I → G} {w : I → L}
    (h : ∀ (n : ℕ) (f : MvPolynomial I L), f.IsHomogeneous n →
      eval v (MvPolynomial.map τ f) = 0 → eval w f = 0)
    (a : J → L) {p : MvPolynomial (J × I) L} {n : ℕ} (hp : p.IsHomogeneous n)
    (he : eval (fun k => τ (a k.1) * v k.2) (MvPolynomial.map τ p) = 0) :
    eval (fun k => a k.1 * w k.2) p = 0 := by
  have h' := h _ _ (hp.aeval (fun k => C (a k.1) * X k.2)
    (fun _ => isHomogeneous_C_mul_X ..)) (by rw [geo_segre_eval]; exact he)
  rw [eval_substitute] at h'
  simpa only [map_mul,eval_C,eval_X] using h'

end
end Bogomolov