import Bogomolov.ArithArchBound
import Bogomolov.ArithIntegralSections

/-! Archimedean coefficient mass controls the replacement minors
which compute the section slope. This comparison is independent
of the auxiliary evaluation sample. -/
namespace Bogomolov
open Module NumberField Matrix Real
noncomputable section

variable {X I F K : Type*} [Field F] [Field K] [Fintype I] {P : X → I → F}
    {s : X → F} {τ : F →+* ℂ} {a : ℝ}

theorem arith_cramer_map {J : Type*} [Fintype J] [DecidableEq J]
    (τ : F →+* ℂ) (A : Matrix J J F) (x : J → F) (i : J) :
    τ (A.cramer x i) = (τ.mapMatrix A).cramer (τ ∘ x) i := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,RingHom.map_det]
  congr 1
  ext j k
  by_cases hk : k = i <;> simp [Matrix.updateCol,hk]

theorem arith_arch_minor {b : I → ℂ} (h : ∀ x, τ (s x) = ∑ i, b i * τ (P x i))
    (d : MinorRows P) (j : Fin (arithRank P)) :
    τ (sectionCoordinates P s (d,j)) =
      ∑ i, b i * τ (chartMinor P (Function.update d j i)) := by
  have he : τ ∘ (s ∘ sectionSample P) =
      ∑ i, b i • (τ ∘ ((fun x => P x i) ∘ sectionSample P)) := by
    funext l
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h]
  rw [sectionCoordinates,sectionMinor_apply,arith_cramer_map,he,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,← arith_cramer_map,← sectionMinor_apply,
    sectionMinor_coordinate]

variable {σ : K →+* F} (C : SeriesChart P σ)

theorem SeriesChart.arch_replacement {x : Fin (arithRank P) → K} {b : I → ℂ}
    (h : ∀ y, τ (C.section x y) = ∑ i, b i * τ (P y i))
    (d : MinorRows P) (j : Fin (arithRank P)) :
    (τ.comp σ) (replaceMinors C.table x (d,j)) =
      ∑ i, b i * (τ.comp σ) (minors C.table (Function.update d j i)) := by
  have he := arith_arch_minor h d j
  simp only [C.replacement_eq,C.chartMinor_eq,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,map_mul] at he
  have ht : τ (sectionMatrix P C.basis).det ≠ 0 :=
    (map_ne_zero τ).mpr (sectionMatrix_nonzero P C.member C.independent)
  apply mul_left_cancel₀ ht
  rw [Finset.mul_sum]
  exact he.trans (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem SeriesChart.arch_minor_estimate {x : Fin (arithRank P) → K}
    (h : ArchCoefficients τ P (C.section x) a)
    (v : InfinitePlace K) (he : τ.comp σ = v.embedding) :
    coordNorm v.val (replaceMinors C.table x) ≤ exp (-a) * coordNorm v.val (minors C.table) := by
  obtain ⟨b,hb,h⟩ := h
  have h₀ := coordNorm_nonneg v.val (minors C.table)
  apply coordNorm_le _ (mul_nonneg (exp_pos _).le h₀)
  rintro ⟨d,j⟩
  have he' := C.arch_replacement h d j
  rw [he] at he'
  change v _ ≤ _
  rw [← v.norm_embedding_eq,he']
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hb h₀)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,v.norm_embedding_eq]
  exact mul_le_mul_of_nonneg_left (Finite.le_ciSup_of_le _ le_rfl) (norm_nonneg _)

end
end Bogomolov
