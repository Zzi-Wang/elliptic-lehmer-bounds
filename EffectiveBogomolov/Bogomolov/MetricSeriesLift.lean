import Bogomolov.MetricGaugeLimit
import Bogomolov.ArithArchDescent

/-! Extending an arithmetic section basis by homogeneous polynomials.
The evaluation identities are valid on the full geometric cone over
the complex closure. -/

open Set Filter Module MeasureTheory MvPolynomial Matrix
namespace Bogomolov
noncomputable section

variable {X A I K F : Type*} [Field K] [Field F] [Fintype I]
    {P : X → I → F} {σ : K →+* F} {n : ℕ}
    (C : SeriesChart (seriesPower P n) σ) (τ : F →+* ℂ)

theorem SeriesChart.metricPolynomial_exists (j : Fin (arithRank (seriesPower P n))) :
    ∃ p : MvPolynomial I F, p.IsHomogeneous n ∧ ∀ x, eval (P x) p = C.basis j x := by
  obtain ⟨f,hf⟩ := section_linear _ (C.member j)
  obtain ⟨p,hp,he⟩ := dual_veronese n f
  exact ⟨p,hp,fun x => (he _).trans (hf x).symm⟩

def SeriesChart.metricLift (j : Fin (arithRank (seriesPower P n))) : MvPolynomial I ℂ :=
  MvPolynomial.map τ (C.metricPolynomial_exists j).choose

theorem SeriesChart.metricLift_homogeneous (j : Fin (arithRank (seriesPower P n))) :
    (C.metricLift τ j).IsHomogeneous n :=
  (C.metricPolynomial_exists j).choose_spec.1.map τ

theorem SeriesChart.metricLift_eval (j : Fin (arithRank (seriesPower P n))) (x : X) :
    eval (τ ∘ P x) (C.metricLift τ j) = τ (C.basis j x) := by
  rw [SeriesChart.metricLift,← MvPolynomial.map_eval,(C.metricPolynomial_exists j).choose_spec.2]

theorem SeriesChart.metricLift_independent {R : A → I → ℂ} {S : Set A}
    (h : ∀ x, ∃ y ∈ S, ∃ c : ℂ, τ ∘ P x = c • R y) :
    MetricSectionIndependent R S (C.metricLift τ) := by
  intro z hz
  by_contra! hh
  let M := sectionMatrix (seriesPower P n) C.basis
  have hu : IsUnit (τ.mapMatrix M) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    exact (map_ne_zero τ).mpr (sectionMatrix_nonzero _ C.member C.independent))
  apply hz
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  let x := sectionSample (seriesPower P n) i
  obtain ⟨y,hy,c,hc⟩ := h x
  have he : eval (τ ∘ P x) (metricCoefSum (C.metricLift τ) z) = 0 := by
    rw [hc,(metricCoefSum_homogeneous (C.metricLift_homogeneous τ) z).eval_smul,hh _ hy,mul_zero]
  rw [metricCoefSum_eval] at he
  simp_rw [C.metricLift_eval] at he
  change ∑ j, τ (C.basis j x) * z j = 0
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans he

theorem SeriesChart.metricLift_section (z : Fin (arithRank (seriesPower P n)) → K) (x : X) :
    eval (τ ∘ P x) (metricCoefSum (C.metricLift τ) ((τ.comp σ) ∘ z)) = τ (C.section z x) := by
  rw [metricCoefSum_eval,SeriesChart.section,Finset.sum_apply,map_sum]
  simp only [C.metricLift_eval,Function.comp_apply,RingHom.comp_apply,Pi.smul_apply,smul_eq_mul,
    map_mul]

theorem SeriesChart.metricLift_column {x : I → ℂ}
    (hx : x ∈ metricCone (fun a => τ ∘ P a)) (j : Fin n → I) :
    eval x (metricCoefSum (C.metricLift τ) ((τ.comp σ) ∘ coefficientColumn C.table j)) =
      veronese n x j := by
  rw [← eval_tensorForm]
  apply metricCone_eval hx (metricCoefSum_homogeneous (C.metricLift_homogeneous τ) _)
    (tensorForm_hom _)
  intro a
  rw [C.metricLift_section,eval_tensorForm]
  have he : C.section (coefficientColumn C.table j) = fun x => seriesPower P n x j :=
    (C.expand j).symm
  simp only [he,seriesPower,veronese,map_prod,Function.comp_apply]

end
end Bogomolov
