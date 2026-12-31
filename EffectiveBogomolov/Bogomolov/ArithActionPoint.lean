import Bogomolov.ActionField
import Bogomolov.GeoTanSegreLaw

/-! An extension of the coefficient embedding to the algebraic
closure determines a homomorphism into the same complex group. -/
namespace Bogomolov
open Set NumberField MvPolynomial
noncomputable section

variable {A B I F : Type*} [Field F]
    {P : A → I → F} {Q : B → I → ℂ} {τ : F →+* ℂ}

theorem arith_mapped_pair {f : A → B}
    (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x = c • Q (f x)) (x y : A) :
    ∃ c : ℂ, c ≠ 0 ∧ τ ∘ segre P x y = c • segre Q (f x) (f y) := by
  obtain ⟨a,ha,he⟩ := h x
  obtain ⟨b,hb,hf⟩ := h y
  refine ⟨a*b,mul_ne_zero ha hb,funext fun i => ?_⟩
  change τ (P x i.1 * P y i.2) = (a*b) * (Q (f x) i.1 * Q (f y) i.2)
  have h₁ : τ (P x i.1) = a * Q (f x) i.1 := congrFun he _
  have h₂ : τ (P y i.2) = b * Q (f y) i.2 := congrFun hf _
  rw [map_mul,h₁,h₂,mul_mul_mul_comm]

variable [AddCommGroup A] [AddCommGroup B]

theorem arith_reparam_add (H : PolarizedModel P) (G : PolarizedModel Q)
    (f : A → B) (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x = c • Q (f x))
    (he : ∀ i, MvPolynomial.map τ (H.forms i) = G.forms i) (x y : A) :
    f (x+y) = f x + f y := by
  obtain ⟨a,ha,h₁⟩ := arith_mapped_pair h x y
  obtain ⟨b,hb,h₂⟩ := arith_mapped_pair h (x+y) (x-y)
  obtain ⟨c,hc,h₃⟩ := H.image x y
  obtain ⟨d,hd,h₄⟩ := G.image (f x) (f y)
  have h₀ (i : I × I) :
      τ c * b * segre Q (f (x+y)) (f (x-y)) i =
        a^2 * d * segre Q (f x+f y) (f x-f y) i := by
    have h' := MvPolynomial.map_eval τ (segre P x y) (H.forms i)
    rw [he,h₁,(G.quadratic i).eval_smul,congrFun h₃ i,congrFun h₄ i,
      Pi.smul_apply,smul_eq_mul,map_mul] at h'
    have hv : τ (segre P (x+y) (x-y) i) = b * segre Q (f (x+y)) (f (x-y)) i :=
      congrFun h₂ i
    rw [hv,Pi.smul_apply,smul_eq_mul] at h'
    simpa only [mul_assoc] using h'
  have hn := mul_ne_zero ((map_ne_zero τ).mpr hc) hb
  apply congrArg Prod.fst (geo_segre_separates G (f (x+y),f (x-y)) (f x+f y,f x-f y)
    (a^2*d/(τ c*b)) (div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hd) hn) ?_)
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hn,mul_comm _ (τ c*b)]
  exact h₀ i

variable [Fintype I] [CharZero F] {K : IntermediateField ℚ F} {σ : F →+* ℂ}

omit [AddCommGroup A] in
theorem ConeOver.solution (h : ConeOver P K)
    (he : τ.comp K.val.toRingHom = σ.comp K.val.toRingHom) {x : A} (hp : P x ≠ 0) :
    metricSolution P σ (τ ∘ P x) := by
  have h₁ : τ ∘ P x ∈ metricCone (fun a => τ ∘ P a) :=
    (metricCone_map_iff τ _).mpr ⟨hp,fun _ hf => hf.2 x⟩
  rw [h.extension_eq he,metricCone_extension] at h₁
  exact h₁

variable [DecidableEq I] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    {H : PolarizedModel P} {Y : Type*} {l : Ultrafilter Y}
    (D : GeoExtension σ l) (he : τ.comp K.val.toRingHom = σ.comp K.val.toRingHom)

include he in
theorem ActionField.law_map (h : ActionField H K) (i : I × I) :
    MvPolynomial.map τ (H.forms i) = MvPolynomial.map σ (H.forms i) := by
  classical
  exact coefficient_agreement h.forms he (show H.forms i ∈ lawCoefficients H from
    Finset.mem_image_of_mem _ (Finset.mem_univ i))

include he in
theorem ActionField.representative (h : ActionField H K) (D : GeoExtension σ l) (x : A) :
    ∃ y : D.points H.toKummerPresentation, ∃ c : ℂ, c ≠ 0 ∧
      τ ∘ P x = c • D.coords H.toKummerPresentation y := by
  have hm := h.group.solution he (H.nonzero x)
  exact D.representative H.toKummerPresentation _ hm.1 hm.2

end
end Bogomolov
