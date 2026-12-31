import Bogomolov.ArithFiberCut
import Bogomolov.OrbitPair

/-! The same doubling graphs and arbitrary pullbacks by signed
endomorphisms in every extension of a fixed place. -/
namespace Bogomolov
open Set NumberField MvPolynomial
noncomputable section
variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ} {S T : Set A}
    (h : ActionField H K) (v : InfinitePlace K) (he : τ.comp K.val.toRingHom = v.embedding)

def arithPlaceCoords (H : PolarizedModel P) (v : InfinitePlace K) :=
  (geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation

def arithPlaceEnd (H : PolarizedModel P) (v : InfinitePlace K) (u : geoEndRing H) :=
  (geoExtension (archFiberEmbedding v)).extendEnd H.toKummerPresentation (geoAlgEnd H u)

theorem ActionField.placeOrbit_scale (k : ℕ) (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ orbitPair (arithPlaceCoords H v) k (h.placeMap v he x) =
      c • (τ ∘ orbitPair P k x) := by
  have h₁ (y : A) : ∃ c : ℂ, c ≠ 0 ∧
      arithPlaceCoords H v ((2^k:ℕ) • h.placeMap v he y) =
        c • (τ ∘ P ((2^k:ℕ) • y)) := by
    rw [← map_nsmul]
    exact h.placeMap_scale v he _
  exact arithFiber_scale_diagonal (P := fun y => P ((2^k:ℕ) • y))
    (P' := fun y => arithPlaceCoords H v ((2^k:ℕ) • y)) h₁ (h.placeMap_scale v he) x

theorem ActionField.placeOrbit_image (k : ℕ) (S : Set A) :
    MetricFiberImage (arith_slice (orbitPair P k) S) τ (orbitPair (arithPlaceCoords H v) k)
      (h.placeLocus v he S) :=
  arithFiber_secondary ((archFiberModel H v).orbitPair_regular k).continuous
    (h.placeOrbit_scale v he k) _ (orbitPair_nonzero (archFiberModel H v).nonzero k)

theorem ActionField.placeOrbit_cut (k : ℕ) {p : MvPolynomial (I × I) F} {d : ℕ}
    (hp : p.IsHomogeneous d)
    (ht : ∀ x ∈ T, eval (orbitPair P k x) p = 0)
    (hs : ∃ x ∈ S, eval (orbitPair P k x) p ≠ 0)
    (hd : dimension (orbitPair P k) T + 1 = dimension (orbitPair P k) S)
    (hD : projectiveDegree (orbitPair P k) T = d * projectiveDegree (orbitPair P k) S) :
    let Q := orbitPair (arithPlaceCoords H v) k
    let U := h.placeLocus v he T
    let V := h.placeLocus v he S
    (MvPolynomial.map τ p).IsHomogeneous d ∧
    (∀ y ∈ U, eval (Q y) (MvPolynomial.map τ p) = 0) ∧
    (∃ y ∈ V, eval (Q y) (MvPolynomial.map τ p) ≠ 0) ∧
    dimension Q U + 1 = dimension Q V ∧ projectiveDegree Q U = d * projectiveDegree Q V :=
  arithFiber_cut ((archFiberModel H v).orbitPair_regular k).continuous
    (h.placeOrbit_scale v he k) hp ht hs hd hD

theorem ActionField.placeEnd_scale (u : geoEndRing H) (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ (arithPlaceCoords H v ∘ arithPlaceEnd H v u) (h.placeMap v he x) =
      c • (τ ∘ (P ∘ u.val) x) := by
  rw [Function.comp_apply,arithPlaceEnd,h.placeMap_end v he u x]
  exact h.placeMap_scale v he _

theorem arithPlaceEnd_regular (H : PolarizedModel P) (v : InfinitePlace K) (u : geoEndRing H) :
    ∃ d, RegularSeries (arithPlaceCoords H v) (arithPlaceCoords H v ∘ arithPlaceEnd H v u) d :=
  metricEnd_regular (archFiberModel H v).toKummerPresentation
    ((geoExtension (archFiberEmbedding v)).endomorphism H.toKummerPresentation (geoAlgEnd H u))

theorem ActionField.placeLocus_first (u : geoEndRing H) (S : Set A) :
    firstDegree (arithPlaceCoords H v ∘ arithPlaceEnd H v u) (arithPlaceCoords H v)
      (h.placeLocus v he S) = firstDegree (P ∘ u.val) P S := by
  obtain ⟨_,h₀⟩ := arithPlaceEnd_regular H v u
  exact arithFiber_first_degree (h.placeMap_scale v he) (h.placeEnd_scale v he u) h₀ S

end
end Bogomolov
