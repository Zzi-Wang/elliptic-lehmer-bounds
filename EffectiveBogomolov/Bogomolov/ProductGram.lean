import Bogomolov.ProductDet
import Bogomolov.ProductTrace
import Bogomolov.ProductArea

/-! The Gram matrix of the relative metric on two complex tangent lines. -/
open Set Module Matrix
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def PairMetric (L : planePair E ≃L[ℝ] F) (D C : Module.End ℝ E) : Prop :=
  ∀ x y u v, ⟪L (WithLp.toLp 2 (x,y)),L (WithLp.toLp 2 (u,v))⟫ =
    ⟪x,D u⟫ + ⟪y,D v⟫ + ⟪x,C v⟫ + ⟪y,C u⟫

variable (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ z, J (J z) = -z)

theorem pair_JJ {U : Module.End ℝ E} (hu : ∀ x, U (J x) = J (U x)) (x y : E) :
    ⟪J x,U (J y)⟫ = ⟪x,U y⟫ := by
  rw [hu,J.inner_map_map]

include hJ in
theorem pair_Jleft {U : Module.End ℝ E} (hu : ∀ x, U (J x) = J (U x)) (x y : E) :
    ⟪J x,U y⟫ = -⟪x,U (J y)⟫ := by
  have h := pair_JJ J hu x (J y)
  rw [hJ,map_neg,inner_neg_right] at h
  linarith

variable {L : planePair E ≃L[ℝ] F} {D C : Module.End ℝ E}
    (hD : D.IsSymmetric) (hC : C.IsSymmetric)
    (hd : ∀ x, D (J x) = J (D x)) (hc : ∀ x, C (J x) = J (C x))

include hJ hD hd in
theorem pair_Jorth (x : E) : ⟪x,D (J x)⟫ = 0 := by
  have h := pair_Jleft J hJ hd x x
  rw [← hD,real_inner_comm] at h
  linarith

include hJ hD hC hd hc in
theorem PairMetric.gram (h : PairMetric L D C) (u v : Fin 1 → E) :
    Matrix.gram ℝ (fun i => L (blockFrame (geoPairFrame J u) (geoPairFrame J v) i)) =
      planeGram ⟪u 0,D (u 0)⟫ ⟪v 0,D (v 0)⟫ ⟪u 0,C (v 0)⟫ ⟪u 0,C (J (v 0))⟫ := by
  have h₁ : ⟪v 0,C (u 0)⟫ = ⟪u 0,C (v 0)⟫ := by rw [← hC,real_inner_comm]
  have h₂ : ⟪v 0,C (J (u 0))⟫ = -⟪u 0,C (J (v 0))⟫ := by
    rw [← hC,real_inner_comm,pair_Jleft J hJ hc]
  unfold PairMetric at h
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0] <;>
    simp only [gram_apply,blockFrame,geoPairFrame,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] <;>
    rw [h] <;>
    simp [planeGram,planeEntry,Function.swap,pair_JJ J hd,pair_JJ J hc,pair_Jleft J hJ hd,pair_Jleft J hJ hc,
      pair_Jorth J hJ hD hd,h₁,h₂]

variable [FiniteDimensional ℝ E]

include hJ hC hd hc in
theorem pairForm_lines (u v : Fin 1 → E) :
    pairForm D C (pairProjection (geoPairFrame J u)) (pairProjection (geoPairFrame J v)) =
      ⟪u 0,D (u 0)⟫ * ⟪v 0,D (v 0)⟫ -
        (⟪u 0,C (v 0)⟫^2 + ⟪u 0,C (J (v 0))⟫^2) := by
  rw [pairForm_frame _ _ _ _ hC]
  simp only [GeoPair,Fintype.sum_sum_type,geoPairFrame,Sum.elim_inl,Sum.elim_inr,
    Fin.sum_univ_one,Function.comp_apply,pair_JJ J hd,pair_JJ J hc,pair_Jleft J hJ hc]
  ring


include hJ hD hC hd hc in
theorem PairMetric.factor (h : PairMetric L D C) {n : ℕ} (hn : n = 1)
    (u v : Fin n → E) (hu : Orthonormal ℝ (geoPairFrame J u)) :
    metricPlaneFactor L.toContinuousLinearMap
        (blockFrame (geoPairFrame J u) (geoPairFrame J v)) =
      pairForm D C (pairProjection (geoPairFrame J u)) (pairProjection (geoPairFrame J v)) := by
  subst n
  rw [pairForm_lines J hJ hC hd hc]
  apply planeGram_sqrt (PairMetric.gram J hJ hD hC hd hc h u v)
  intro he
  have h₀ := L.injective (he.trans (map_zero L).symm)
  exact hu.ne_zero (Sum.inl 0) (congrArg (fun z => z.ofLp.1) h₀)

end
end Bogomolov
