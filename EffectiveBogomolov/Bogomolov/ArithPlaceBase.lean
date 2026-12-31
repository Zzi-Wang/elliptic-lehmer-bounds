import Bogomolov.ArithFullBase

/-! Transport the signed cut to the common complex square, preserving
the index type of every coordinate of the original cutting polynomial. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)
    (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ)

def arithFullPlaceBase (H : PolarizedModel P) (v : InfinitePlace K)
    (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ) :=
  arithFullBase (arithPlaceCoords H v) (arithPlaceEnd H v u) σ k W.b W.l

def arithPlaceBase (H : PolarizedModel P) (v : InfinitePlace K)
    (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ) :=
  arithRows (arith_square_rows H u W σ k) (arithFullPlaceBase H v u W σ k)

theorem arithPlaceBase_index
    (y : (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation ×
      (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation) :
    arithPlaceBase H v u W σ k y =
      arithFullPlaceBase H v u W σ k y ∘ arithIndex (arith_square_rows H u W σ k) := rfl

theorem arithFullPlaceBase_regular :
    ∃ d, RegularSeries (segreSquare (arithPlaceCoords H v)) (arithFullPlaceBase H v u W σ k) d := by
  obtain ⟨d,hd⟩ := arithPlaceEnd_regular H v u
  exact arithFullBase_regular (archFiberModel H v) hd σ k W.b W.l

theorem arithFullPlaceBase_nonzero : ∀ x, arithFullPlaceBase H v u W σ k x ≠ 0 :=
  arithFullBase_nonzero (archFiberModel H v).nonzero _ _ _ _ _

theorem ActionField.placeLaw_scale (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧
      lawSeries (orbitPair (arithPlaceCoords H v) k ∘ arithPlaceEnd H v u) σ (h.placePair v he x) =
        c • (τ ∘ lawSeries (orbitPair P k ∘ u.val) σ x) := by
  have h₁ := h.placeMap_end v he u
  have hr (x : A) : arithPlaceEnd H v u (h.placeMap v he x) = h.placeMap v he (u.val x) := h₁ x
  cases σ
  · change ∃ c : ℂ, c ≠ 0 ∧ orbitPair (arithPlaceCoords H v) k
        (arithPlaceEnd H v u (h.placeMap v he x.1-h.placeMap v he x.2)) = _
    rw [← map_sub,hr]
    exact h.placeOrbit_scale v he k _
  · change ∃ c : ℂ, c ≠ 0 ∧ orbitPair (arithPlaceCoords H v) k
        (arithPlaceEnd H v u (h.placeMap v he x.1+h.placeMap v he x.2)) = _
    rw [← map_add,hr]
    exact h.placeOrbit_scale v he k _

theorem ActionField.placeOrbitPair_scale (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧
      segreSquare (orbitPair (arithPlaceCoords H v) k) (h.placePair v he x) =
        c • (τ ∘ segreSquare (orbitPair P k) x) := by
  obtain ⟨a,ha,ha'⟩ := h.placeOrbit_scale v he k x.1
  obtain ⟨b,hb,hb'⟩ := h.placeOrbit_scale v he k x.2
  refine ⟨a*b,mul_ne_zero ha hb,funext fun i => ?_⟩
  simp only [segreSquare,h.placePair_apply,segre,ha',hb',Pi.smul_apply,
    smul_eq_mul,Function.comp_apply,map_mul]
  ring

theorem ActionField.fullPlaceBase_scale (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧ arithFullPlaceBase H v u W σ k (h.placePair v he x) =
      c • (τ ∘ arithFullBase P u.val σ k W.b W.l x) :=
  arithFiber_scale_diagonal (arithFiber_scale_power (h.placeLaw_scale v he u σ k) W.b)
    (arithFiber_scale_power (h.placeOrbitPair_scale v he k) W.l) x

theorem ActionField.placeBase_scale (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧ arithPlaceBase H v u W σ k (h.placePair v he x) =
      c • (τ ∘ squareBase H u W σ k x) :=
  arithRows_scale (arith_square_rows H u W σ k) (h.fullPlaceBase_scale v he u W σ k) x

include h he in
theorem ActionField.placeBase_full :
    sectionSet (arithPlaceBase H v u W σ k) = sectionSet (arithFullPlaceBase H v u W σ k) := by
  obtain ⟨_,hr⟩ := arithFullPlaceBase_regular v u W σ k
  exact arithRows_full (arith_square_rows H u W σ k) (h.fullPlaceBase_scale v he u W σ k)
    hr.continuous (h.placeSquare_univ v he)

end
end Bogomolov
