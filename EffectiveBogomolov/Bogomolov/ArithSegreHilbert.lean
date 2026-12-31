import Bogomolov.ArithTensorBasis

/-! A finite Hilbert-height comparison for the Segre embedding of any
two projective point families, without a regularity hypothesis. -/
namespace Bogomolov
open Module Set
noncomputable section

variable {X Y I K F : Type*} [Field F] [Fintype I] [Fintype K]

omit [Fintype I] [Fintype K] in
theorem veronese_outer (v : X → I → F) (w : Y → K → F) (n : ℕ) :
    let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => K)
    (fun z => veronese n (outerFamily v w z)) =
      (LinearEquiv.funCongrLeft F F e) ∘
        outerFamily (fun x => veronese n (v x)) (fun y => veronese n (w y)) := by
  funext z p
  change (∏ i, v z.1 (p i).1 * w z.2 (p i).2) =
    (∏ i, v z.1 (p i).1) * ∏ i, w z.2 (p i).2
  exact Finset.prod_mul_distrib

omit [Fintype I] [Fintype K] in
theorem tensor_evaluationSpace (v : X → I → F) (w : Y → K → F) (n : ℕ) :
    let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => K)
    evaluationSpace (outerFamily v w) n =
      (Submodule.span F (range
        (outerFamily (fun x => veronese n (v x)) (fun y => veronese n (w y))))).map
          (LinearEquiv.funCongrLeft F F e).toLinearMap := by
  dsimp only
  rw [evaluationSpace,veronese_outer,Set.range_comp,Submodule.map_span]
  rfl

theorem evaluation_rank_outer (v : X → I → F) (w : Y → K → F) (n : ℕ) :
    finrank F (evaluationSpace (outerFamily v w) n) =
      finrank F (evaluationSpace v n) * finrank F (evaluationSpace w n) := by
  rw [tensor_evaluationSpace,LinearEquiv.finrank_map_eq,outer_rank]
  rfl

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem grassHeight_reindex (e : K ≃ I) (W : Submodule F (I → F)) :
    grassHeight (W.map (LinearEquiv.funCongrLeft F F e).toLinearMap) = grassHeight W := by
  let v := fun j => (finBasis F W j).val
  let B := LinearEquiv.funCongrLeft F F e
  have hv : LinearIndependent F v := basis_vectors_independent W (finBasis F W)
  have he : (Submodule.span F (range (B.toLinearMap ∘ v))) = W.map B.toLinearMap := by
    rw [Set.range_comp, ← Submodule.map_span B.toLinearMap (range v)]
    exact congrArg (Submodule.map B.toLinearMap) (basis_vectors_span W (finBasis F W))
  change grassHeight (W.map B.toLinearMap) = _
  rw [← he,grassHeight_span_eq (hv.map' B.toLinearMap (LinearMap.ker_eq_bot.mpr B.injective))]
  let u := Equiv.arrowCongr (Equiv.refl (Fin (finrank F W))) e
  exact absHeight_reindex (minors v) u

theorem segre_grass_bounds [Nonempty X] [Nonempty Y]
    {v : X → I → F} {w : Y → K → F} (hv : ∀ x, v x ≠ 0) (hw : ∀ y, w y ≠ 0) (n : ℕ) :
    let V := evaluationSpace v n
    let W := evaluationSpace w n
    let G := grassHeight (evaluationSpace (outerFamily v w) n)
    let S := (finrank F W : ℝ)*grassHeight V + finrank F V*grassHeight W
    S ≤ G ∧ G ≤ S + Real.log (finrank F V * finrank F W).factorial := by
  dsimp only
  rw [tensor_evaluationSpace,grassHeight_reindex]
  exact grassHeight_outer (fun x => veronese n (v x)) (fun y => veronese n (w y))
    (evaluation_rank_pos hv n) (evaluation_rank_pos hw n)

/-- The dimensional error here will be multiplied by 4⁻ᵏ in the canonical limit. -/
theorem hilbertMean_outer [Nonempty X] [Nonempty Y]
    {v : X → I → F} {w : Y → K → F} (hv : ∀ x, v x ≠ 0) (hw : ∀ y, w y ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    hilbertMean v n + hilbertMean w n ≤ hilbertMean (outerFamily v w) n ∧
    hilbertMean (outerFamily v w) n ≤ hilbertMean v n + hilbertMean w n +
      Real.log (Fintype.card (I × K)) := by
  have hV := evaluation_rank_pos hv n
  have hW := evaluation_rank_pos hw n
  have hF := log_factorial_bound (evaluation_rank_le (outerFamily v w) n)
  rw [evaluation_rank_outer] at hF
  obtain ⟨lo,hi⟩ := segre_grass_bounds hv hw n
  have hi' := hi.trans (add_le_add le_rfl hF)
  rw [Nat.cast_mul] at hi'
  unfold hilbertMean
  rw [evaluation_rank_outer,Nat.cast_mul]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

end
end Bogomolov
