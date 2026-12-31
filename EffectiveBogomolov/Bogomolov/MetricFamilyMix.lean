import Bogomolov.MetricFamilyArch

/-! Tensoring two families with repetitions. The induced Hermitian
form is the sum, counted with multiplicity. The corresponding
projective coordinates are the scaled diagonal series up to an
explicit permutation. -/

open Set Module LinearMap
namespace Bogomolov
noncomputable section

variable {ι κ I A F R : Type*}

def metricRepeatedUnion (u : ι → R) (v : κ → R) (a b : ℕ) :
    ((Fin a × ι) ⊕ (Fin b × κ)) → R :=
  Sum.elim (u ∘ Prod.snd) (v ∘ Prod.snd)

def metricRepeated (u : ι → R) (n : ℕ) : Fin n × ι → R := u ∘ Prod.snd

theorem metricRepeatedUnion_id [One R] {u : ι → R} {v : κ → R} {a b : ℕ}
    (hv : ∃ j, v j = 1) (hb : 0 < b) :
    ∃ k, metricRepeatedUnion u v a b k = 1 := by
  obtain ⟨j,hj⟩ := hv
  exact ⟨Sum.inr (⟨0,hb⟩,j),hj⟩

theorem metricRepeated_id [One R] {v : κ → R} {n : ℕ} (hv : ∃ j, v j = 1) (hn : 0 < n) :
    ∃ k, metricRepeated v n k = 1 := by
  obtain ⟨j,hj⟩ := hv
  exact ⟨(⟨0,hn⟩,j),hj⟩

variable [Fintype ι] [Fintype κ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : R → Module.End ℝ E)

theorem metricRepeated_gram (u : ι → R) (n : ℕ) :
    metricFamilyGram (φ ∘ metricRepeated u n) = n • metricFamilyGram (φ ∘ u) := by
  simp [metricFamilyGram,Fintype.sum_prod_type,metricRepeated]

theorem metricRepeatedUnion_gram (u : ι → R) (v : κ → R) (a b : ℕ) :
    metricFamilyGram (φ ∘ metricRepeatedUnion u v a b) =
      a • metricFamilyGram (φ ∘ u) + b • metricFamilyGram (φ ∘ v) := by
  simp [metricFamilyGram,Fintype.sum_sum_type,Fintype.sum_prod_type,metricRepeatedUnion]

theorem metricRepeatedUnion_eq (u : ι → R) (v : κ → R) (a b : ℕ)
    (h : metricFamilyGram (φ ∘ u) = metricFamilyGram (φ ∘ v)) :
    metricFamilyGram (φ ∘ metricRepeatedUnion u v a b) =
      metricFamilyGram (φ ∘ metricRepeated v (a+b)) := by
  rw [metricRepeatedUnion_gram,metricRepeated_gram,h,add_smul]

variable [Field F] [AddCommGroup A] [Fintype I] (P : A → I → F)

theorem metricRepeated_degree (u : ι → R) (f : R → AddMonoid.End A) (n : ℕ) (S : Set A) :
    projectiveDegree (metricFamily P (f ∘ metricRepeated u n)) S =
      projectiveDegree (seriesPower (metricFamily P (f ∘ u)) n) S := by
  classical
  let e := Equiv.curry (Fin n) ι I
  have h : metricFamily P (f ∘ metricRepeated u n) =
      metricReindex (seriesPower (metricFamily P (f ∘ u)) n) e := by
    funext x w
    rw [metricFamily,Fintype.prod_prod_type]
    rfl
  rw [h,metricReindex_degree]

theorem metricRepeatedUnion_degree (u : ι → R) (v : κ → R) (f : R → AddMonoid.End A)
    (a b : ℕ) (S : Set A) :
    projectiveDegree (metricFamily P (f ∘ metricRepeatedUnion u v a b)) S =
      projectiveDegree (scaledDiagonal (metricFamily P (f ∘ u)) (metricFamily P (f ∘ v)) a b) S := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow _ _ I).trans
    ((Equiv.curry (Fin a) ι I).prodCongr (Equiv.curry (Fin b) κ I))
  let Q := scaledDiagonal (metricFamily P (f ∘ u)) (metricFamily P (f ∘ v)) a b
  have h : metricFamily P (f ∘ metricRepeatedUnion u v a b) = metricReindex Q e := by
    funext x w
    rw [metricFamily,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
    rfl
  rw [h,metricReindex_degree]

end
end Bogomolov
