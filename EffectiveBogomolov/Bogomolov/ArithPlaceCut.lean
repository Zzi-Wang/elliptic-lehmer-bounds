import Bogomolov.ArithPlaceBase

/-! Every homogeneous equation in the signed coordinates of the
arithmetic square retains its index set, zero locus and Hilbert
degree relation on the geometric square at the chosen embedding. -/
namespace Bogomolov
open Set NumberField MvPolynomial
noncomputable section
variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ} {S T : Set (A × A)}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)
    (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ)

theorem arithPlaceBase_regular :
    ∃ d, RegularSeries (segreSquare (arithPlaceCoords H v)) (arithPlaceBase H v u W σ k) d := by
  obtain ⟨d,hd⟩ := arithFullPlaceBase_regular v u W σ k
  refine ⟨d,sectionSet_regular_right (Q := arithFullPlaceBase H v u W σ k) ?_ hd⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨arithIndex (arith_square_rows H u W σ k) i,rfl⟩

include h he in
theorem ActionField.placeBase_nonzero :
    ∀ x, arithPlaceBase H v u W σ k x ≠ 0 :=
  sectionSet_nonzero (h.placeBase_full v he u W σ k).ge (arithFullPlaceBase_nonzero v u W σ k)

include h he in
theorem ActionField.placeBase_norm (x) :
    coordNorm complexValue (arithPlaceBase H v u W σ k x) =
      coordNorm complexValue (arithFullPlaceBase H v u W σ k x) :=
  sectionSet_coordNorm (h.placeBase_full v he u W σ k) _ x

include h he in
theorem ActionField.placeBase_topology :
    zariski (arithPlaceBase H v u W σ k) = zariski (segreSquare (arithPlaceCoords H v)) := by
  obtain ⟨_,hf⟩ := arithFullPlaceBase_regular v u W σ k
  obtain ⟨_,hi⟩ := arithFullBase_inverse (archFiberModel H v).nonzero
    (arithPlaceEnd H v u) σ k W.b W.hl
  rw [sectionSet_topology (h.placeBase_full v he u W σ k)]
  exact le_antisymm (continuous_id_iff_le.mp hi.continuous)
    (continuous_id_iff_le.mp hf.continuous)

theorem ActionField.placeBase_image (T : Set (A × A)) :
    MetricFiberImage (arith_slice (squareBase H u W σ k) T) τ (arithPlaceBase H v u W σ k)
      (h.placeSquare v he T) := by
  obtain ⟨_,hr⟩ := arithPlaceBase_regular v u W σ k
  exact arithFiber_secondary hr.continuous (h.placeBase_scale v he u W σ k) T
    (h.placeBase_nonzero v he u W σ k)

theorem ActionField.placeBase_hilbert (T : Set (A × A)) :
    hilbert (locusIdeal (arithPlaceBase H v u W σ k) (h.placeSquare v he T)) =
      hilbert (locusIdeal (squareBase H u W σ k) T) := by
  obtain ⟨_,hr⟩ := arithPlaceBase_regular v u W σ k
  exact arithFiber_secondary_hilbert hr.continuous (h.placeBase_scale v he u W σ k) T

theorem ActionField.placeBase_cut
    {p : MvPolynomial ((Fin W.b → ((H.orbitEnd k u.val).signed σ).Index) ×
      (Fin W.l → (I × I) × I × I)) F} {d : ℕ} (hp : p.IsHomogeneous d)
    (ht : ∀ x ∈ T, eval (squareBase H u W σ k x) p = 0)
    (hs : ∃ x ∈ S, eval (squareBase H u W σ k x) p ≠ 0)
    (hd : dimension (squareBase H u W σ k) T + 1 = dimension (squareBase H u W σ k) S)
    (hD : projectiveDegree (squareBase H u W σ k) T = d * projectiveDegree (squareBase H u W σ k) S) :
    let Q := arithPlaceBase H v u W σ k
    let U := h.placeSquare v he T
    let V := h.placeSquare v he S
    (MvPolynomial.map τ p).IsHomogeneous d ∧
    (∀ y ∈ U, eval (Q y) (MvPolynomial.map τ p) = 0) ∧
    (∃ y ∈ V, eval (Q y) (MvPolynomial.map τ p) ≠ 0) ∧
    dimension Q U + 1 = dimension Q V ∧ projectiveDegree Q U = d * projectiveDegree Q V := by
  obtain ⟨_,hr⟩ := arithPlaceBase_regular v u W σ k
  exact arithFiber_cut hr.continuous (h.placeBase_scale v he u W σ k) hp ht hs hd hD

end
end Bogomolov
