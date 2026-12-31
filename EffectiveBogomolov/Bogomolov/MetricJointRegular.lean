import Bogomolov.MetricJointSections

/-! Every individual factor of a signed tensor system is regular on
the original Segre square. Also, this construction respects scalar
extension at the level of projective points. -/

open Set
namespace Bogomolov
noncomputable section

variable {I A B F : Type*} [Field F] [Fintype I] [AddCommGroup A] [AddCommGroup B]
    {P : A → I → F} (H : KummerPresentation P)

include H in
omit [Fintype I] in
theorem metricPair_regular (b : Bool) : RegularSeries (segreSquare P) (P ∘ metricPairMap b) 1 := by
  cases b
  · exact square_series_snd H.nonzero
  · exact square_series_fst H.nonzero

include H in
theorem metricSign_regular (σ : Bool) : RegularSeries (segreSquare P) (P ∘ metricSignMap σ) 2 := by
  cases σ
  · exact H.regular_difference
  · exact H.regular_sum

variable {u : A →+ A} {m : ℕ} (hu : RegularSeries P (P ∘ u) m)

include H hu in
theorem metricSlot_regular (σ : Bool) (a d r : ℕ) (i : MetricSlotIndex a d r) :
    ∃ n, RegularSeries (segreSquare P) (P ∘ metricSlotMap u σ a d r i) n := by
  rcases i with i | i | i
  · exact ⟨_,(metricSign_regular H σ).trans (hu.pull (metricSignMap σ))⟩
  · exact ⟨_,(metricPair_regular H i.2).trans (hu.pull (metricPairMap i.2))⟩
  · exact ⟨_,metricPair_regular H i.2⟩

include H hu in
theorem metricJointMap_regular [IsAlgClosed F] (k : ℕ) (σ : Bool) (a d r : ℕ)
    (i : MetricJointIndex a d r) :
    ∃ n, RegularSeries (segreSquare P) (P ∘ metricJointMap k u σ a d r i) n := by
  rcases i with ⟨i,_|_⟩
  · exact metricSlot_regular H hu σ a d r i
  · obtain ⟨n,hn⟩ := metricSlot_regular H hu σ a d r i
    exact ⟨_,hn.trans ((H.regular_multiple k).pull (metricSlotMap u σ a d r i))⟩

theorem metricNode_regular [IsAlgClosed F] [CharZero F] (H : PolarizedModel P)
    (u : GeoAlgebraicEnd P) (k : ℕ) (σ : Bool) (W : SquareWeights) (N i : ℕ)
    (j : MetricNodeIndex W N i) :
    ∃ n, RegularSeries (segreSquare P) (P ∘ metricNodeMap k u.toAddMonoidHom σ W N i j) n := by
  obtain ⟨_,hu⟩ := metricEnd_regular H.toKummerPresentation u
  exact metricJointMap_regular H.toKummerPresentation hu _ _ _ _ _ j


variable (f : A →+ B) {v : B →+ B} (hf : ∀ x, v (f x) = f (u x))

include hf in
theorem metricSlotMap_natural (σ : Bool) (a d r : ℕ) (i : MetricSlotIndex a d r) (x : A × A) :
    metricSlotMap v σ a d r i (f x.1,f x.2) = f (metricSlotMap u σ a d r i x) := by
  rcases i with i | ⟨i,b⟩ | ⟨i,b⟩
  · cases σ
    · change v (f x.1 - f x.2) = f (u (x.1 - x.2))
      rw [← map_sub,hf]
    · change v (f x.1 + f x.2) = f (u (x.1 + x.2))
      rw [← map_add,hf]
  · cases b <;> exact hf _
  · cases b <;> rfl

include hf in
theorem metricNodeMap_natural (σ : Bool) (W : SquareWeights) (N i k : ℕ)
    (j : MetricNodeIndex W N i) (x : A × A) :
    metricNodeMap k v σ W N i j (f x.1,f x.2) = f (metricNodeMap k u σ W N i j x) := by
  rcases j with ⟨j,_|_⟩
  · exact metricSlotMap_natural f hf σ _ _ _ j x
  · change (2^k:ℕ) • metricSlotMap v σ _ _ _ j (f x.1,f x.2) =
      f ((2^k:ℕ) • metricSlotMap u σ _ _ _ j x)
    rw [metricSlotMap_natural f hf,map_nsmul]

include hf in
omit [Fintype I] in
theorem metricNode_natural {R : B → I → ℂ} (τ : F →+* ℂ)
    (he : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ R (f x) = c • (τ ∘ P x)) (σ : Bool) (W : SquareWeights)
    (N i k : ℕ) (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧ metricJoint R (metricNodeMap k v σ W N i) (f x.1,f x.2) =
      c • (τ ∘ metricJoint P (metricNodeMap k u σ W N i) x) := by
  choose c hc h using fun j => he (metricNodeMap k u σ W N i j x)
  refine ⟨∏ j, c j,Finset.prod_ne_zero_iff.mpr (fun j _ => hc j),?_⟩
  funext w
  rw [Pi.smul_apply,Function.comp_apply,metricJoint,metricJoint,map_prod,smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [metricNodeMap_natural f hf,h]
  rfl

end
end Bogomolov
