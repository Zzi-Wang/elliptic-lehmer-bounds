import Bogomolov.FormTests
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Algebra.MvPolynomial.Funext

open MeasureTheory MvPolynomial Filter Set
noncomputable section
namespace Bogomolov
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem line_evaluation (p : MvPolynomial I ℂ) (v x : I → ℂ) :
    ∃ q : Polynomial ℂ, ∀ t : ℝ,
      q.eval (t:ℂ) = eval (t • x + (1-t) • v) p := by
  let b (j : I) : Polynomial ℂ :=
    Polynomial.X * Polynomial.C (x j) + (1-Polynomial.X) * Polynomial.C (v j)
  let a := eval₂Hom Polynomial.C b
  refine ⟨a p,fun t => ?_⟩
  have he : (Polynomial.evalRingHom (t:ℂ)).comp a = eval (t • x + (1-t) • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a]
    · intro j
      simp [a,b,Algebra.smul_def]
      exact mul_comm _ _
  exact RingHom.congr_fun he p

omit [Fintype I] in
theorem line_nonzero {p : MvPolynomial I ℂ} {v : I → ℂ} (hv : eval v p ≠ 0)
    (x : I → ℂ) :
    ∀ᵐ t : ℝ, eval (t • x + (1-t) • v) p ≠ 0 := by
  obtain ⟨q,hq⟩ := line_evaluation p v x
  have hn : q ≠ 0 := by
    intro hz
    have h := hq 0
    simp [hz] at h
    exact hv h.symm
  have hf := (Polynomial.finite_setOfPred_isRoot hn).preimage
    (f := Complex.ofReal) Complex.ofReal_injective.injOn
  apply ae_iff.mpr
  refine measure_mono_null ?_ (hf.measure_zero volume)
  intro t ht
  rw [mem_ofPred_eq,not_not] at ht
  exact (hq t).trans ht

/-- A polynomial that is not identically zero vanishes on a null set.
The proof restricts to lines through a fixed point outside its zeros. -/
theorem ae_polynomial_nonzero {p : MvPolynomial I ℂ} (hp : p ≠ 0) :
    ∀ᵐ x : I → ℂ, eval x p ≠ 0 := by
  have he : ∃ v : I → ℂ, eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun v => by rw [h,map_zero])
  obtain ⟨v,hv⟩ := he
  have hc : Continuous (fun w : (I → ℂ) × ℝ =>
      eval (w.2 • w.1 + (1-w.2) • v) p) :=
    (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have h : ∀ᵐ t : ℝ, ∀ᵐ x : I → ℂ, eval (t • x + (1-t) • v) p ≠ 0 :=
    (Measure.ae_ae_comm (isOpen_ne_fun hc continuous_const).measurableSet).mp
      (ae_of_all _ (line_nonzero hv))
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  obtain ⟨t,ht,h0⟩ := (h.and hn).exists
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (I → ℂ))
    (inv_ne_zero h0)).comp (quasiMeasurePreserving_add_left volume (-((1-t) • v)))
  filter_upwards [hq.ae ht] with x hx
  simpa [Function.comp_apply,smul_smul,h0,add_comm,add_left_comm] using hx


theorem ae_algebraicIndependent (k : Subfield ℂ) [Countable k] :
    ∀ᵐ t : I → ℂ, AlgebraicIndependent k t := by
  have : Countable (MvPolynomial I k) := AddMonoidAlgebra.coeff_injective.countable
  have h : ∀ᵐ t : I → ℂ, ∀ p : MvPolynomial I k, p ≠ 0 → aeval t p ≠ 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p = 0
    · exact ae_of_all _ fun _ h => (h hp).elim
    have hn : map (algebraMap k ℂ) p ≠ 0 :=
      (map_ne_zero_iff _ (map_injective (algebraMap k ℂ) (algebraMap k ℂ).injective)).mpr hp
    filter_upwards [ae_polynomial_nonzero hn] with t ht _
    rwa [eval_map] at ht
  filter_upwards [h] with t ht
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q he
  exact sub_eq_zero.mp (by_contra fun hn => ht _ hn (by rw [map_sub,he,sub_self]))

end Bogomolov
end
