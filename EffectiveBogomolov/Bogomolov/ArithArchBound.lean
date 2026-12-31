import Bogomolov.SectionTensor
import Bogomolov.MetricCone
import Bogomolov.ArithSeriesPower

/-! Sup estimates on complex cones give exponential bounds on
coefficient masses of all sufficiently high powers. -/
namespace Bogomolov
open Filter MvPolynomial Set Real
noncomputable section

variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}
    {s : X → F} {τ : F →+* ℂ} {a : ℝ} {n : ℕ}

def ArchBound (τ : F →+* ℂ) (P : X → I → F) (n : ℕ) (s : X → F) (a : ℝ) :=
  ∃ p : MvPolynomial I ℂ, p.IsHomogeneous n ∧
    (∀ x, τ (s x) = eval (τ ∘ P x) p) ∧
    ∀ y ∈ metricCone (fun x => τ ∘ P x),
      ‖eval y p‖ ≤ exp (-a)*coordNorm complexValue y ^ n

def ArchCoefficients (τ : F →+* ℂ) (P : X → I → F) (s : X → F) (a : ℝ) :=
  ∃ b : I → ℂ, (∑ i, ‖b i‖) ≤ exp (-a) ∧ ∀ x, τ (s x) = ∑ i, b i * τ (P x i)

omit [Fintype I] in
theorem archCone_closed (R : X → I → F) :
    projectivelyClosed (fun z : metricCone R => z.val) := by
  intro z hz he
  have hm : z ∈ metricCone R := by
    refine ⟨hz,fun f hf => he f ⟨hf.1,fun x => x.prop.2 f hf⟩⟩
  exact ⟨⟨z,hm⟩,1,one_ne_zero,(one_smul F _).symm⟩

omit [Fintype I] in
theorem arch_coords_nonzero (τ : F →+* ℂ) (hp : ∀ x, P x ≠ 0) (x : X) :
    τ ∘ P x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
  exact Function.ne_iff.mpr ⟨i,(map_ne_zero τ).mpr hi⟩

omit [Fintype I] in
theorem arch_veronese (τ : F →+* ℂ) (n : ℕ) (p : I → F) (i : Fin n → I) :
    veronese n (τ ∘ p) i = τ (veronese n p i) := by simp [veronese]

theorem ArchBound.coefficients (h : ArchBound τ P n s a) (hp : ∀ x, P x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ArchCoefficients τ (seriesPower P (m*n)) (s^m) (m*(a-ε)) := by
  obtain ⟨p,hd,he,hp'⟩ := h
  let A := fun x => τ ∘ P x
  let X' := metricCone A
  let R := fun z : X' => z.val
  let q := C (exp a : ℂ) * p
  have hq : q.IsHomogeneous n := hd.C_mul _
  have h₀ (z : X') : ‖eval (R z) q‖ ≤ coordNorm complexValue (R z)^n := by
    unfold q
    rw [map_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (hp' _ z.prop) (exp_pos a).le).trans_eq
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  filter_upwards [section_tensor_bound R (archCone_closed A) q hq h₀ hε] with m hm
  rw [Nat.mul_comm]
  obtain ⟨b,hb,hb'⟩ := hm
  refine ⟨fun i => (exp (-(m:ℝ)*a) : ℂ) * b i,?_,fun x => ?_⟩
  · simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq (by
      rw [← exp_add];congr 1;ring)
  · have h₁ := hb' ⟨A x,metricCone_mk (arch_coords_nonzero τ hp) x⟩
    change (eval (τ ∘ P x) q)^m = ∑ i, b i * veronese (n*m) (τ ∘ P x) i at h₁
    unfold q at h₁
    simp only [map_mul,eval_C,mul_pow,← he,arch_veronese] at h₁
    rw [Pi.pow_apply,map_pow]
    simp only [seriesPower,mul_assoc,← Finset.mul_sum]
    rw [← h₁,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,← exp_natCast_mul,
      ← exp_add,neg_mul,neg_add_cancel,exp_zero,Complex.ofReal_one,one_mul]

end
end Bogomolov
