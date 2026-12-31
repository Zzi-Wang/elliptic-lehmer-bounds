import Bogomolov.MetricPlaceChange
import Bogomolov.ArithArchProduct

/-! Arithmetic descent of archimedean sections. A table of homogeneous
sections over the smaller field records all linear relations among the
columns. Consequently the cone and the chosen polynomial representative
are unchanged when the complex embedding is prolonged differently. -/

open Set Filter Topology Module MeasureTheory MvPolynomial Matrix
namespace Bogomolov
noncomputable section

variable {X I F K : Type*} [Field F] [Field K] [Fintype I]
    {P : X → I → F} {σ : K →+* F} (C : SeriesChart P σ)
    (τ : F →+* ℂ)

theorem SeriesChart.metricIndependent {z : Fin (arithRank P) → ℂ}
    (h : ∀ x, ∑ j, z j * τ (C.basis j x) = 0) : z = 0 := by
  let M := sectionMatrix P C.basis
  have hu : IsUnit (τ.mapMatrix M) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    exact (map_ne_zero τ).mpr (sectionMatrix_nonzero _ C.member C.independent))
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  change ∑ j, τ (C.basis j (sectionSample P i)) * z j = 0
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (h _)

theorem SeriesChart.metricExpansion (b : I → ℂ) (x : X) :
    ∑ i, b i * τ (P x i) =
      ∑ j, (∑ i, b i * (τ.comp σ) (C.table j i)) * τ (C.basis j x) := by
  have he (i : I) : τ (P x i) = ∑ j, (τ.comp σ) (C.table j i) * τ (C.basis j x) := by
    calc
      _ = τ ((∑ j, σ (C.table j i) • C.basis j) x) := congrArg τ (congrFun (C.expand i) x)
      _ = _ := by simp [Finset.sum_apply]
  simp_rw [he,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

variable {τ} {υ : F →+* ℂ} (hu : υ.comp σ = τ.comp σ)

include hu in
theorem SeriesChart.metric_transfer (b : I → ℂ) (z : Fin (arithRank P) → K)
    (h : ∀ x, τ (C.section z x) = ∑ i, b i * τ (P x i)) :
    ∀ x, υ (C.section z x) = ∑ i, b i * υ (P x i) := by
  have hs (v : F →+* ℂ) (x) :
      v (C.section z x) = ∑ j, (v.comp σ) (z j) * v (C.basis j x) := by
    simp [SeriesChart.section,Finset.sum_apply]
  let a := fun j => (τ.comp σ) (z j) - ∑ i, b i * (τ.comp σ) (C.table j i)
  have ha : a = 0 := by
    apply C.metricIndependent τ
    intro x
    unfold a
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [← hs,← C.metricExpansion,h,sub_self]
  intro x
  rw [hs,C.metricExpansion,hu]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * υ (C.basis j x))
    (sub_eq_zero.mp (congrFun ha j))

variable {n : ℕ} (B : SeriesChart (seriesPower P n) σ)

include hu in
theorem SeriesChart.metric_transfer_poly {p : MvPolynomial I ℂ} (hp : p.IsHomogeneous n)
    (z : Fin (arithRank (seriesPower P n)) → K)
    (h : ∀ x, τ (B.section z x) = eval (τ ∘ P x) p) :
    ∀ x, υ (B.section z x) = eval (υ ∘ P x) p := by
  obtain ⟨b,hb⟩ := homogeneous_tensor hp
  have he (v : F →+* ℂ) (x : X) :
      eval (v ∘ P x) p = ∑ i, b i * v (seriesPower P n x i) := by
    rw [hb]
    simp [seriesPower,veronese]
  exact fun x => (B.metric_transfer hu b z (fun y => (h y).trans (he τ y)) x).trans (he υ x).symm

include hu in
theorem SeriesChart.metricLift_transfer (z : Fin (arithRank (seriesPower P n)) → K) (x : X) :
    υ (B.section z x) =
      eval (υ ∘ P x) (metricCoefSum (B.metricLift τ) ((τ.comp σ) ∘ z)) :=
  B.metric_transfer_poly hu (metricCoefSum_homogeneous (B.metricLift_homogeneous τ) _) z
    (fun y => (B.metricLift_section τ z y).symm) x

include hu B in
theorem SeriesChart.metric_transfer_zero {p : MvPolynomial I ℂ} (hp : p.IsHomogeneous n)
    (h : ∀ x, eval (τ ∘ P x) p = 0) :
    ∀ x, eval (υ ∘ P x) p = 0 := by
  have h₀ : B.section 0 = 0 := by simp [SeriesChart.section]
  intro x
  have he := B.metric_transfer_poly hu hp 0 (fun y => by rw [h,h₀,Pi.zero_apply,map_zero]) x
  rwa [h₀,Pi.zero_apply,map_zero,eq_comm] at he

include hu in
theorem metricCone_transfer (C : ∀ k, SeriesChart (seriesPower P k) σ) :
    metricCone (fun x => υ ∘ P x) = metricCone (fun x => τ ∘ P x) := by
  have he : equations (fun x => υ ∘ P x) = equations (fun x => τ ∘ P x) := by
    ext p
    constructor
    · rintro ⟨⟨d,hd⟩,h⟩
      exact ⟨⟨d,hd⟩,(C d).metric_transfer_zero hu.symm hd h⟩
    · rintro ⟨⟨d,hd⟩,h⟩
      exact ⟨⟨d,hd⟩,(C d).metric_transfer_zero hu hd h⟩
  rw [metricCone,metricCone,he]

end
end Bogomolov
