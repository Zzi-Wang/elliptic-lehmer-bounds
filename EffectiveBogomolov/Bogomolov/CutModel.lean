import Bogomolov.GeoTanPolarFormula
import Bogomolov.OrbitIndex

/-! A metric on the presentation used for cutting. All degrees and
sections use the same weight on the universal cover. -/

open Set Module MeasureTheory MvPolynomial
namespace Bogomolov
noncomputable section

variable {E I A J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] [Fintype J]
    {P : A → I → ℂ}

def GeoCutModel (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (Q : A → J → ℂ) (L : Module.End ℝ E) (k : ℕ) (C : ℝ) : Prop :=
  ∃ b : E → ℝ, (∀ x, 0 < b x) ∧
    (∀ x, coordNorm complexValue (Q (geoUniform D e x))*b x ∈ Icc (Real.exp (-C)) (Real.exp C)) ∧
    (∀ i, Continuous (fun x => ‖Q (geoUniform D e x) i‖ * b x)) ∧
    ∀ S : Set A, IntegralProper P S → ∀ d : ℕ, 0 < d → ∀ p : MvPolynomial J ℂ,
    p.IsHomogeneous d → (∃ y ∈ S, eval (Q y) p ≠ 0) →
    GeoSectionData D e S (fun x => (‖eval (Q (geoUniform D e x)) p‖ * b x ^ d)^2)
      L (d * graphScale k)

end
end Bogomolov
