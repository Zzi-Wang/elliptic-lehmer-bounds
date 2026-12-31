import Bogomolov.GeoTanConjugateLocus

/-! A uniform estimate for all algebraic conjugates of one sparse
power cut in a fixed metric chart. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    {ι : Type*} {G : ι → E → E →L[ℝ] E}
open InnerProductSpace

open MvPolynomial

variable {B J F : Type*} [Fintype J] [Field F] (Q : A → J → ℂ) (P₀ : B → J → F)

def GeoSelected (L : Module.End ℝ E) (G : ι → E → E →L[ℝ] E)
    (k : ℕ) (ε : ℝ) (S : Set A) (n : ℕ) : Prop :=
  ∀ S₀ T₀ : Set B, ∀ f : ArithPowerCut P₀ S₀ T₀ n, ∀ τ : F →+* ℂ,
  ∀ T : Set A, IntegralProper P T → T ⊆ S → dimension P S = dimension P T + 1 →
    (∀ y ∈ T, eval (Q y) (MvPolynomial.map τ f.p) = 0) →
    (∃ y ∈ S, eval (Q y) (MvPolynomial.map τ f.p) ≠ 0) →
    (metricCellMeasure D e T).real univ = ((↑(n^2+1:ℕ):ℝ)*graphScale k) *
      (∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
    ∀ i, GeoCutApprox D e S T L (G i) ((↑(n^2+1:ℕ):ℝ)*graphScale k) ε

theorem geo_select_of_power_bounds {k n : ℕ} {C ε : ℝ} {b : E → ℝ}
    (hTol : GeoCutTolerance D e L G k C ε)
    (hs : IntegralProper P S) (hb : ∀ x, 0 < b x)
    (hdata : ∀ d : ℕ, 0 < d → ∀ p : MvPolynomial J ℂ, p.IsHomogeneous d →
      (∃ y ∈ S, eval (Q y) p ≠ 0) →
      GeoSectionData D e S (fun x => (‖eval (Q (geoUniform D e x)) p‖ * b x ^ d)^2)
        L (d * graphScale k))
    (hpow : ∀ S₀ T₀ : Set B, ∀ f : ArithPowerCut P₀ S₀ T₀ n, ∀ τ : F →+* ℂ,
      ∃ U : Set E, MeasurableSet U ∧
        (metricCellMeasure D e S).real U ≤ (hTol S hs).choose ∧
        (∀ x, ‖eval (Q (geoUniform D e x)) (MvPolynomial.map τ f.p)‖ * b x ^ (n^2+1) ≤
          Real.exp ((↑(n^2+1:ℕ):ℝ)*(C+1))) ∧
        (∀ x ∉ U, Real.exp (-((↑(n^2+1:ℕ):ℝ)*(C+1))) ≤
          ‖eval (Q (geoUniform D e x)) (MvPolynomial.map τ f.p)‖ * b x ^ (n^2+1))) :
    GeoSelected D e Q P₀ L G k ε S n := by
  intro S₀ T₀ f τ T ht hst hd ht' hne hm
  obtain ⟨U,hU,hμ,h₁,h₂⟩ := hpow S₀ T₀ f τ
  have h := hdata _ (Nat.succ_pos _) _ (f.degree.map τ) hne
  refine (hTol S hs).choose_spec.2 T ht hst hd _ (Nat.succ_pos (n^2))
    (fun x => ‖eval (Q (geoUniform D e x)) (MvPolynomial.map τ f.p)‖*b x^(n^2+1))
    h ?_ hm U hU hμ (fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (hb x).le _)) h₁ h₂
  intro x hx
  rw [ht' _ hx,norm_zero,zero_mul]

end
end Bogomolov