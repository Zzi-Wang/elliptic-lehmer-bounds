import Bogomolov.MetricTwist

/-! Average over all embeddings. Upon restriction to an infinite place
of the smaller field, the embedding or its conjugate is chosen to agree
with the specified representative there. At a real place the average
counts both members of each complex pair upstairs. -/

open NumberField Module Projectivization
namespace Bogomolov
noncomputable section

variable {I K L M : Type*} [Field K] [Field L] [Field M]

open scoped Classical in
def alignedEmbedding (ι : K →+* L) (σ : L →+* ℂ) :=
  if (InfinitePlace.mk (σ.comp ι)).embedding = σ.comp ι then σ
  else ComplexEmbedding.conjugate σ

theorem alignedEmbedding_restrict (ι : K →+* L) (σ : L →+* ℂ) :
    (alignedEmbedding ι σ).comp ι = (InfinitePlace.mk (σ.comp ι)).embedding := by
  unfold alignedEmbedding
  split
  · exact (by assumption : (InfinitePlace.mk (σ.comp ι)).embedding = σ.comp ι).symm
  · exact ((InfinitePlace.embedding_mk_eq _).resolve_left (by assumption)).symm

theorem alignedEmbedding_tower (ι : K →+* L) (ρ : L →+* M) (σ : M →+* ℂ) :
    (alignedEmbedding (ρ.comp ι) σ).comp ρ = alignedEmbedding ι (σ.comp ρ) := by
  unfold alignedEmbedding
  rw [RingHom.comp_assoc]
  split <;> rfl

def embeddedPoint (σ : K →+* ℂ) {x : I → K} (hx : x ≠ 0) :
    Projectivization ℂ (I → ℂ) :=
  Projectivization.mk ℂ (σ ∘ x) (by simpa [Function.ne_iff] using hx)

theorem embeddedPoint_scale (σ : K →+* ℂ) {x : I → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    embeddedPoint σ (smul_ne_zero hc hx) = embeddedPoint σ hx := by
  apply (Projectivization.mk_eq_mk_iff' ..).mpr
  exact ⟨σ c,by ext; simp⟩

theorem alignedEmbedding_point (ι : K →+* L) (ρ : L →+* M) (σ : M →+* ℂ)
    {x : I → L} (hx : x ≠ 0) :
    embeddedPoint (alignedEmbedding (ρ.comp ι) σ)
      (show ρ ∘ x ≠ 0 by simpa [Function.ne_iff] using hx) =
    embeddedPoint (alignedEmbedding ι (σ.comp ρ)) hx := by
  rw [← alignedEmbedding_tower]
  rfl

variable [NumberField K] [NumberField L] [NumberField M]

def embeddingMean (f : (K →+* ℂ) → ℝ) := (∑ σ, f σ) / finrank ℚ K

theorem embeddingMean_places (f : InfinitePlace K → ℝ) :
    embeddingMean (fun σ => f (InfinitePlace.mk σ)) = archMean f := by
  classical
  rw [embeddingMean,archMean_div,← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine congrArg (fun t : ℝ => t / finrank ℚ K) (Finset.sum_congr rfl fun v _ => ?_)
  rw [← InfinitePlace.card_filter_mk_eq,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun σ h => congrArg f (Finset.mem_filter.mp h).2

open scoped Classical in
theorem embedding_extension_count [Algebra K L] (σ : K →+* ℂ) :
    Fintype.card {τ : L →+* ℂ // τ.comp (algebraMap K L) = σ} = finrank K L := by
  let _ : Algebra K ℂ := σ.toAlgebra
  let e : {τ : L →+* ℂ // τ.comp (algebraMap K L) = σ} ≃ (L →ₐ[K] ℂ) :=
    { toFun := fun τ => { τ.val with commutes' := fun x => DFunLike.congr_fun τ.prop x }
      invFun := fun f => ⟨f.toRingHom,RingHom.ext fun x => f.commutes x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (AlgHom.card K L ℂ)

theorem embeddingMean_extension (ι : K →+* L) (f : (K →+* ℂ) → ℝ) :
    embeddingMean (fun σ => f (σ.comp ι)) = embeddingMean f := by
  classical
  let _ := ι.toAlgebra
  have h : ∑ σ : L →+* ℂ, f (σ.comp ι) = (finrank K L:ℝ) * ∑ τ, f τ := by
    rw [← Finset.sum_fiberwise Finset.univ (fun σ : L →+* ℂ => σ.comp ι),Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← embedding_extension_count (L := L) τ,Fintype.card_subtype,← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ => congrArg f (Finset.mem_filter.mp hσ).2
  rw [embeddingMean,embeddingMean,h,← finrank_mul_finrank ℚ K L,Nat.cast_mul]
  have hn : 0 < (finrank K L:ℝ) := Nat.cast_pos.mpr finrank_pos
  field_simp

theorem embeddingMean_const (a : ℝ) :
    embeddingMean (fun _ : K →+* ℂ => a) = a :=
  (embeddingMean_places (fun _ : InfinitePlace K => a)).trans (archMean_const _)

theorem embeddingMean_bound {f : (K →+* ℂ) → ℝ} {C : ℝ} (hf : ∀ σ, |f σ| ≤ C) :
    |embeddingMean f| ≤ C := by
  conv_rhs => rw [← embeddingMean_const (K := K) C]
  rw [embeddingMean,embeddingMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun σ _ => hf σ)) (Nat.cast_nonneg _)


variable (W : InfinitePlace K → Projectivization ℂ (I → ℂ) → ℝ)

def metricPointVariation (ι : K →+* L) {x : I → L} (hx : x ≠ 0) :=
  embeddingMean fun σ => W (InfinitePlace.mk (σ.comp ι)) (embeddedPoint (alignedEmbedding ι σ) hx)

omit [NumberField K] in
theorem metricPointVariation_extension (ι : K →+* L) (ρ : L →+* M)
    {x : I → L} (hx : x ≠ 0) :
    metricPointVariation W (ρ.comp ι) (show ρ ∘ x ≠ 0 by simpa [Function.ne_iff] using hx) =
      metricPointVariation W ι hx := by
  unfold metricPointVariation
  rw [← embeddingMean_extension ρ]
  exact congrArg embeddingMean (funext fun σ =>
    congrArg (W _) (alignedEmbedding_point ι ρ σ hx))

omit [NumberField K] in
theorem metricPointVariation_scale (ι : K →+* L) {x : I → L} (hx : x ≠ 0)
    {c : L} (hc : c ≠ 0) :
    metricPointVariation W ι (smul_ne_zero hc hx) = metricPointVariation W ι hx := by
  unfold metricPointVariation
  simp_rw [fun σ => embeddedPoint_scale σ hx hc]

theorem metricPointVariation_self {x : I → K} (hx : x ≠ 0) :
    metricPointVariation W (RingHom.id K) hx =
      archMean (fun v => W v (metricArchPoint v hx)) := by
  rw [metricPointVariation,← embeddingMean_places]
  apply congrArg embeddingMean
  funext σ
  have h : alignedEmbedding (RingHom.id K) σ = (InfinitePlace.mk σ).embedding :=
    alignedEmbedding_restrict (RingHom.id K) σ
  rw [h]
  rfl

end
end Bogomolov
