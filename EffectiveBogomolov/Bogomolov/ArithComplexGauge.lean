import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Complex norms on a fixed space of section coefficients. The unit
determinant is computed with columns in the specified closed unit ball.
Complex conjugation is a condition on the entire family of norms. -/
namespace Bogomolov
open Set Matrix Real
noncomputable section

structure ComplexGauge (J : Type*) where
  size : (J → ℂ) → ℝ
  nonneg : ∀ z, 0 ≤ size z
  positive : ∀ z, z ≠ 0 → 0 < size z
  scale : ∀ (a : ℂ) z, size (a • z) = ‖a‖ * size z
  triangle : ∀ z w, size (z+w) ≤ size z + size w

structure ConjugateGauge (K J : Type*) [Field K] where
  gauge : (K →+* ℂ) → ComplexGauge J
  conjugate : ∀ (v : K →+* ℂ) (z : J → ℂ),
    (gauge ((starRingEnd ℂ).comp v)).size ((starRingEnd ℂ) ∘ z) = (gauge v).size z

variable {I J K : Type*} [Field K]

theorem ComplexGauge.zero (N : ComplexGauge J) : N.size 0 = 0 := by
  simpa using N.scale 0 0

def ComplexGauge.unitColumns (N : ComplexGauge J) (Z : Matrix J J ℂ) : Prop :=
  ∀ j, N.size (fun i => Z i j) ≤ 1

variable [Fintype J] [DecidableEq J]

def ComplexGauge.determinants (N : ComplexGauge J) :=
  {r : ℝ | ∃ Z : Matrix J J ℂ, N.unitColumns Z ∧ ‖Z.det‖ = r}

def ComplexGauge.unitDet (N : ComplexGauge J) : ℝ := sSup N.determinants

def ComplexGauge.logDet (N : ComplexGauge J) : ℝ := Real.log N.unitDet

def archChartDet [Fintype I] (v : K →+* ℂ) (A : J → I → K) :=
  sSup (range (fun b : J → I => ‖(Matrix.of (fun i j => v (A i (b j)))).det‖))

def archChartLog [Fintype I] (v : K →+* ℂ) (A : J → I → K) :=
  Real.log (archChartDet v A)

theorem ComplexGauge.det_mem (N : ComplexGauge J) {Z : Matrix J J ℂ} (h : N.unitColumns Z) :
    ‖Z.det‖ ∈ N.determinants := ⟨Z,h,rfl⟩

end
end Bogomolov
