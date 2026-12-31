import Bogomolov.ArithDeterminant
import Bogomolov.MetricPlaces

/-! Coordinates over a field of definition for a projective linear
series. The matrix of evaluations can be over a larger algebraic field. -/
namespace Bogomolov
open Matrix Module Set
noncomputable section

variable {I J X F K : Type*} [Field F] [Field K]

def coefficientColumn (v : J → I → K) (i : I) (j : J) := v j i

def replaceMinors [Fintype J] [DecidableEq J] (v : J → I → K) (x : J → K)
    (a : (J → I) × J) := (pivot v a.1).cramer x a.2

theorem replaceMinors_column [Fintype J] [DecidableEq J] (v : J → I → K)
    (a : J → I) (j : J) (i : I) :
    replaceMinors v (coefficientColumn v i) (a,j) = minors v (Function.update a j i) := by
  rw [replaceMinors,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_apply,dotProduct]
  exact pivot_adjugate_entry _ _ _ _

variable [Fintype I] (P : X → I → F)

structure SeriesChart (P : X → I → F) (σ : K →+* F) where
  basis : Fin (arithRank P) → X → F
  table : Fin (arithRank P) → I → K
  independent : LinearIndependent F basis
  member : ∀ j, basis j ∈ linearSeries P
  expand : ∀ i, (fun x => P x i) =
    ∑ j, σ (table j i) • basis j

variable {P} {σ : K →+* F} (C : SeriesChart P σ)

def SeriesChart.section (x : Fin (arithRank P) → K) :=
  ∑ j, σ (x j) • C.basis j

omit [Fintype I] in
theorem SeriesChart.section_mem (x : Fin (arithRank P) → K) :
    C.section x ∈ linearSeries P :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (C.member _)

theorem SeriesChart.section_sample (x : Fin (arithRank P) → K) :
    C.section x ∘ sectionSample P =
      sectionMatrix P C.basis *ᵥ (σ ∘ x) := by
  funext i
  rw [Function.comp_apply,SeriesChart.section,Finset.sum_apply,Matrix.mulVec_apply,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem SeriesChart.chartMatrix_eq (a : MinorRows P) :
    chartMatrix P a = sectionMatrix P C.basis * σ.mapMatrix (pivot C.table a) := by
  ext i j
  change P (sectionSample P i) (a j) = _
  have h := congrFun (C.expand (a j)) (sectionSample P i)
  rw [h,Finset.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem SeriesChart.chartMinor_eq :
    chartMinor P = (sectionMatrix P C.basis).det • (σ ∘ minors C.table) := by
  funext a
  rw [chartMinor,C.chartMatrix_eq,Matrix.det_mul,← RingHom.map_det,pivot_det]
  rfl

theorem SeriesChart.minors_ne : minors C.table ≠ 0 := by
  intro h
  apply chartMinor_nonzero P
  rw [C.chartMinor_eq,h]
  ext
  simp

theorem SeriesChart.replacement_eq (x : Fin (arithRank P) → K) :
    sectionCoordinates P (C.section x) =
      (sectionMatrix P C.basis).det • (σ ∘ replaceMinors C.table x) := by
  funext a
  rw [sectionCoordinates,sectionMinor_apply,Matrix.cramer_apply,C.section_sample,
    C.chartMatrix_eq,← Matrix.mul_updateCol,Matrix.det_mul,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,replaceMinors,Matrix.cramer_apply,RingHom.map_det]
  congr 2
  ext i j
  by_cases h : j = a.2 <;> simp [Matrix.updateCol,h]

theorem absHeight_embedding [Finite J] [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (σ : K →+* F) (x : J → K) : absHeight (σ ∘ x) = normalizedHeight x := by
  let E := σ.toRatAlgHom.fieldRange
  let f : K →ₐ[ℚ] E := σ.toRatAlgHom.rangeRestrict
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨k,hk⟩ := z.prop
    exact ⟨k,Subtype.ext hk⟩
  have : FiniteDimensional ℚ E := FiniteDimensional.of_surjective f.toLinearMap hf
  have : NumberField E := {}
  let _ : Algebra K E := f.toRingHom.toAlgebra
  exact (absHeight_coe E (f ∘ x)).trans (normalizedHeight_baseChange E x)

variable [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem SeriesChart.height :
    grassHeight (Submodule.span F (Set.range P)) = normalizedHeight (minors C.table) := by
  have he : grassHeight (Submodule.span F (Set.range P)) = absHeight (chartMinor P) := by
    rw [Bogomolov.chartMinor_eq,grassHeight_eq _ (sectionBasis P)]
    rfl
  rw [he,C.chartMinor_eq,absHeight_smul _ (sectionMatrix_nonzero P C.member C.independent),
    absHeight_embedding]

theorem SeriesChart.slope (x : Fin (arithRank P) → K) :
    sectionSlope P (C.section x) = normalizedHeight (minors C.table) -
      normalizedHeight (replaceMinors C.table x) := by
  rw [sectionSlope_height,C.height,C.replacement_eq,
    absHeight_smul _ (sectionMatrix_nonzero P C.member C.independent),absHeight_embedding]

end
end Bogomolov
