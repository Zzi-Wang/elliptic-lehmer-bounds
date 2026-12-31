import Bogomolov.MetricArchTransfer

/-! A local product condition at the chosen representatives implies
the conjugation-invariant global condition on all complex embeddings. -/

open Set NumberField MvPolynomial
open scoped ComplexConjugate
namespace Bogomolov
noncomputable section

variable {I J X F : Type*} [Field F] [Fintype I] [Fintype J] {P : X → I → F}
    {Q : X → J → F} {τ : F →+* ℂ} {n : ℕ}

theorem ArchBound.of_conjugate {s : X → F} {a : ℝ}
    (h : ArchBound (ComplexEmbedding.conjugate τ) P n s a) :
    ArchBound τ P n s a := by
  obtain ⟨p,hp,he,hb⟩ := h
  refine ⟨MvPolynomial.map (starRingEnd ℂ) p,hp.map _,fun x => ?_,fun y hy => ?_⟩
  · have hx := congrArg (starRingEnd ℂ) (he x)
    have h₁ : conj (ComplexEmbedding.conjugate τ (s x)) = τ (s x) := Complex.conj_conj _
    have h₂ : conj ∘ (ComplexEmbedding.conjugate τ ∘ P x) = τ ∘ P x := funext fun _ =>
      Complex.conj_conj _
    rw [h₁,MvPolynomial.map_eval,h₂] at hx
    exact hx
  · have h' := hb (conj ∘ y) ((metricCone_map_iff (P := fun x => τ ∘ P x)
      (starRingEnd ℂ) y).mpr hy)
    have h₁ : coordNorm complexValue (conj ∘ y) = coordNorm complexValue y := by
      exact congrArg iSup (funext fun _ => Complex.norm_conj _)
    have h₂ : conj ∘ (conj ∘ y) = y := funext fun _ => Complex.conj_conj _
    have h₃ := MvPolynomial.map_eval (starRingEnd ℂ) (conj ∘ y) p
    rw [h₂] at h₃
    rw [← h₃,Complex.norm_conj]
    rwa [h₁] at h'

variable {K : Type*} [Field K] [IsTotallyComplex K] {σ : K →+* F}
    (C : SeriesChart (seriesPower P n) σ) (D : SeriesChart (seriesPower Q n) σ)
    (G : InfinitePlace K → ComplexGauge (Fin (powerRank P n)))
    (H : InfinitePlace K → ComplexGauge (Fin (powerRank Q n)))

theorem metricGaugeProduct_places {δ : ℝ}
    (h : ∀ (v : InfinitePlace K) (τ : F →+* ℂ), τ.comp σ = v.embedding →
      ∀ (x : Fin (powerRank P n) → K) (y : Fin (powerRank Q n) → K) (a b : ℝ),
        (G v).size (v.embedding ∘ x) ≤ Real.exp (-a) →
        (H v).size (v.embedding ∘ y) ≤ Real.exp (-b) →
        ArchBound τ (diagonalSeries P Q) n (C.section x * D.section y) (a+b-n*δ)) :
    GaugeProduct C D (metricPairedGauge G) (metricPairedGauge H) δ := by
  intro υ x y a b hx hy
  let v := InfinitePlace.mk (υ.comp σ)
  rcases InfinitePlace.embedding_mk_eq (υ.comp σ) with hu|hu
  · change v.embedding = υ.comp σ at hu
    rw [← hu,metricPairedGauge_embedding] at hx hy
    exact h v υ hu.symm x y a b hx hy
  · have he : (ComplexEmbedding.conjugate υ).comp σ = v.embedding := hu.symm
    have hc (z : Fin (powerRank P n) → K) :
        (G v).size (v.embedding ∘ z) =
          ((metricPairedGauge G).gauge (υ.comp σ)).size ((υ.comp σ) ∘ z) := by
      rw [← metricPairedGauge_embedding G v,← he]
      exact (metricPairedGauge G).conjugate (υ.comp σ) ((υ.comp σ) ∘ z)
    have hc' (z : Fin (powerRank Q n) → K) :
        (H v).size (v.embedding ∘ z) =
          ((metricPairedGauge H).gauge (υ.comp σ)).size ((υ.comp σ) ∘ z) := by
      rw [← metricPairedGauge_embedding H v,← he]
      exact (metricPairedGauge H).conjugate (υ.comp σ) ((υ.comp σ) ∘ z)
    exact ArchBound.of_conjugate (h v _ he x y a b ((hc _).trans_le hx) ((hc' _).trans_le hy))

end
end Bogomolov
