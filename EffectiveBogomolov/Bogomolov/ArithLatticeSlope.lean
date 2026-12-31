import Bogomolov.ArithLatticeRank

/-! All lattice points in a small parallelepiped give sections above
a common arithmetic slope. The loss is independent of the entries
of the coordinate matrix. -/
namespace Bogomolov
open Module Set Real
noncomputable section
variable {X I F K J T : Type*} [Field K] [NumberField K] [Field F] [Fintype I]
    {P : X → I → F} {σ : K →+* F} (C : SeriesChart P σ)
    [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype J] [Fintype T] [Nonempty J] {w : T → K}

theorem SeriesChart.lattice_level_member (hw : w ≠ 0)
    (b : J → T × I) (q : J → ℚ) {k : ℕ} (hq : ∀ j, |q j| ≤ ((2:ℚ)^k)⁻¹)
    {x : Fin (arithRank P) → K} (hx : x ∈ columnLattice C.table w)
    (he : x = ∑ j, (q j:K) • integralColumns C.table w (b j)) :
    C.section x ∈ smallSeries P (k * log 2 - (normalizedHeight w + log (Fintype.card J))) := by
  by_cases hn : x = 0
  · rw [hn,C.section_zero]
    exact Submodule.zero_mem _
  apply Submodule.subset_span
  refine ⟨C.section_mem _,C.section_ne hn,?_⟩
  rw [C.slope]
  linarith [lattice_height_bound hw C.minors_ne hx hn b q hq he]

theorem SeriesChart.lattice_level_rank (hw : w ≠ 0)
    (b : J → T × I) (c : J → columnLattice C.table w →ₗ[ℤ] ℚ)
    (he : ∀ z : columnLattice C.table w,
      z.val = ∑ j, (c j z:K) • integralColumns C.table w (b j)) (k : ℕ) :
    finrank ℤ (latticeLevel c k) ≤
      finrank ℚ K * finrank F (smallSeries P (k * log 2 -
        (normalizedHeight w + log (Fintype.card J)))) := by
  let M := columnLattice C.table w
  have : Module.Finite ℤ (columnLattice C.table w) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  let L := latticeLevel c k
  let S := {z : M | ∀ i, |c i z| ≤ ((2:ℚ)^k)⁻¹}
  let U := Submodule.span K (M.subtype '' S)
  let f := M.subtype.comp L.subtype
  have hi : Function.Injective f := M.subtype_injective.comp L.subtype_injective
  have h : ∀ z : L, f z ∈ U := by
    have hs : L ≤ (U.restrictScalars ℤ).comap M.subtype := by
      apply Submodule.span_le.mpr
      exact fun z hz => Submodule.subset_span (s := M.subtype '' S) ⟨z,hz,rfl⟩
    exact fun z => hs z.prop
  apply (arith_integral_rank_le U f hi h).trans
  refine Nat.mul_le_mul_left _ ?_
  have := smallSeries_finite P (k * log 2 - (normalizedHeight w + log (Fintype.card J)))
  apply C.section_rank U
  apply C.section_span
  rintro _ ⟨z,hz,rfl⟩
  exact C.lattice_level_member hw b (fun j => c j z) hz z.prop (he z)

variable [DecidableEq J]

theorem SeriesChart.lattice_maximum_bound (hw : w ≠ 0)
    (b : J → T × I) (u : J → columnLattice C.table w)
    (hu : ∀ j, (u j).val = integralColumns C.table w (b j))
    (B : Basis J ℤ (columnLattice C.table w))
    (hi : LinearIndependent ℤ u) (hdet : B.det u ≠ 0)
    (c : J → columnLattice C.table w →ₗ[ℤ] ℚ)
    (hc : ∀ i j, c i (u j) = if i = j then 1 else 0)
    (he : ∀ z : columnLattice C.table w, z.val = ∑ j, (c j z:K) • (u j).val) :
    log ((B.det u).natAbs:ℝ) ≤ finrank ℚ K *
      (seriesDegree P + arithRank P * (normalizedHeight w + log (Fintype.card J) + log 2)) := by
  have : Module.Finite ℤ (columnLattice C.table w) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have h₀ : 0 ≤ normalizedHeight w :=
    div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ := Real.log_natCast_nonneg (Fintype.card J)
  have hs := C.lattice_level_rank hw b c (fun z => by simpa only [hu] using he z)
  exact dyadic_degree_lower P u c B hi hdet hc (add_nonneg h₀ h₁) hs

end
end Bogomolov
