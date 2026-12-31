import Bogomolov.CutOrbit
import Bogomolov.ArithSignedDegree

/-! Mixed degree of the unperturbed square on a signed cut,
computed by subtracting three surface degrees. -/

open scoped Pointwise
open Set Module NumberField MeasureTheory
namespace Bogomolov
noncomputable section

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

omit [DecidableEq I] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem orbitFamily_split (k : ℕ) :
    (H.orbitFamily k).split = H.squareModel.orbitFamily k := by
  rw [H.orbitFamily_eq,SectionFamily.split_add,H.squareModel.orbitFamily_eq,
    sectionFamily_pull,family_split_eq,family_split_eq,sectionFamily_pull]
  rfl

variable (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    {T : Set A} {U : Set (A × A)} {k d : ℕ}
    (ht : IntegralProper P T) (hd : dimension P T = 1)
    (hf : ProjectiveFlag (squareBase H u W σ k) (T ×ˢ T) U 1 d)

include ht hd hf in
theorem signedCut_curve :
    @IsIrreducible _ (zariski (segreSquare P)) U ∧ dimension (segreSquare P) U = 1 := by
  have hi := hf.integral
  rw [geo_square_topology H u W σ k] at hi
  have hT : @IsIrreducible _ (zariski (orbitPair P k)) T := by
    rw [H.orbitPair_topology]; exact ht.integral
  have h₁ := signed_surface_dim (orbitPair_nonzero H.nonzero k) (endFamily_regular H u k)
    (H.orbitPair_signedRegular k) W.hl hT
    ((H.orbitPair_degree hT.1 k).1.trans hd) hf.start_integral
  have hr := (hf.degree (squareBase_nonzero H u W σ k) (r := 1) h₁).1
  exact ⟨hi,(geo_square_dimension H u W σ k hi).symm.trans hr⟩

include ht hd hf in
theorem signedCut_polarization :
    let X := (H.orbitFamily k).split
    let Y := squareCutFamily H u W σ k
    let Z := T ×ˢ T
    2 * graphScale k * (projectiveDegree (segreSquare P) U : ℝ) =
      d * (((X+Y).degree Z:ℝ)-X.degree Z-Y.degree Z) := by
  have hT : @IsIrreducible _ (zariski (orbitPair P k)) T := by
    rw [H.orbitPair_topology]
    exact ht.integral
  have h₀ := signed_curve_degrees (orbitPair_nonzero H.nonzero k) (H.orbitPair_closed k)
    (H.orbitPair_signedRegular k) (endFamily_regular H u k) (endFamily_regular H u k)
    Nat.one_pos Nat.one_pos W.hl hT ((H.orbitPair_degree hT.1 k).1.trans hd) hf (a := 0)
  have h₁ := h₀.2
  change 2*(splitFamily (H.orbitFamily k) (H.orbitEnd k u.val) 0 1).degree U =
    d * (((splitFamily (H.orbitFamily k) (H.orbitEnd k u.val) 0 1 +
      squareCutFamily H u W σ k).degree (T ×ˢ T)) - _ - _) at h₁
  simp only [splitFamily,zero_smul,one_smul,zero_add] at h₁
  obtain ⟨hi,hU⟩ := signedCut_curve H u W σ ht hd hf
  have h₂ : ((H.orbitFamily k).split).degree U =
      ((1+4^k:ℕ):ℤ) * projectiveDegree (segreSquare P) U := by
    rw [orbitFamily_split,PolarizedModel.orbitFamily,sectionFamily_degree,
      (H.squareModel.orbitPair_degree hi.1 k).2,hU,pow_one]
  rw [h₂] at h₁
  have h₃ := congrArg (Int.cast (R := ℝ)) h₁
  push_cast at h₃
  dsimp only [graphScale]
  rw [mul_assoc]
  push_cast
  exact h₃

end
end Bogomolov
