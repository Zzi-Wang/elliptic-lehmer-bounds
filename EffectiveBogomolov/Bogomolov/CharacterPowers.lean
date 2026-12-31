import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.Completion

/-! A subexponential bound for powers in the quotient seminorm,
using the separated completion of the quotient. -/
namespace Bogomolov
open WeakDual UniformSpace Filter Topology
open scoped ENNReal
noncomputable section

theorem character_radius_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (x : A) (h : ∀ f : A →ₐ[ℂ] ℂ, ‖f x‖ ≤ 1) :
    gelfandRadius x ≤ 1 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [← spectrum.spectralRadius_eq_gelfandRadius,spectralRadius_eq_of_unital]
  refine iSup_le fun z => iSup_le fun hz => ?_
  obtain ⟨f,rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h (CharacterSpace.equivAlgHom f))

theorem character_powers_lt {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (x : A) (h : ∀ f : A →ₐ[ℂ] ℂ, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ‖x^k‖ < Real.exp (ε*k) := by
  have ht : gelfandRadius x < Real.exp ε :=
    (character_radius_le x h).trans_lt (Real.one_lt_exp_iff.mpr hε)
  filter_upwards [(tendsto_gelfandRadius x).eventually (gt_mem_nhds ht),eventually_gt_atTop 0]
    with k hk hk'
  have he := pow_lt_pow_left₀ (show ‖x^k‖ ^ (k:ℝ)⁻¹ < Real.exp ε from hk)
    (Real.rpow_nonneg (norm_nonneg _) _) hk'.ne'
  rw [← Real.rpow_mul_natCast (norm_nonneg _),inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_one] at he
  rw [mul_comm ε,Real.exp_natCast_mul]
  exact he

abbrev normCompletion (A : Type*) [SeminormedCommRing A] [NormedAlgebra ℂ A] :
    A →ₐ[ℂ] Completion A :=
  { Completion.coeRingHom with commutes' := fun _ => rfl }

theorem quotient_representative_small {A : Type*} [SeminormedCommRing A] [NormedAlgebra ℂ A]
    (J : Ideal A) (x : A)
    (h : ∀ f : A →ₐ[ℂ] ℂ, (∀ a, ‖f a‖ ≤ ‖a‖) → (∀ a ∈ J, f a = 0) → ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ q : A, q-x^k ∈ J ∧ ‖q‖ < Real.exp (ε*k) := by
  let p := (normCompletion (A ⧸ J)).comp (Ideal.Quotient.mkₐ ℂ J)
  have hp (a : A) : ‖p a‖ = ‖Ideal.Quotient.mk J a‖ :=
    Completion.norm_coe (Ideal.Quotient.mk J a)
  have hh (g : Completion (A ⧸ J) →ₐ[ℂ] ℂ) : ‖g (p x)‖ ≤ 1 := by
    apply h (g.comp p)
    · intro a
      have ht : ‖g (p a)‖ ≤ ‖p a‖ :=
        spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum g (p a))
      exact ht.trans ((hp a).trans_le (Ideal.Quotient.norm_mk_le J a))
    · intro a ha
      have ha' : (Ideal.Quotient.mkₐ ℂ J) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      simp only [p,AlgHom.comp_apply,ha',map_zero]
  filter_upwards [character_powers_lt (p x) hh hε] with k hk
  rw [← map_pow,hp] at hk
  obtain ⟨q,hq,hq'⟩ := Ideal.Quotient.norm_mk_lt (Ideal.Quotient.mk J (x^k)) (sub_pos.mpr hk)
  exact ⟨q,Ideal.Quotient.eq.mp hq,by linarith⟩

end
end Bogomolov

