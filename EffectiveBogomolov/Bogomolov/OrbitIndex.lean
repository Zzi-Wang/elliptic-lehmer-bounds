import Bogomolov.SignedHorizontal
import Bogomolov.GeoTanEndRing

/-! Signed horizontal terms for the graph embeddings, with their
original multiplication and cut degrees retained. -/
namespace Bogomolov
open Set Filter
open scoped Pointwise
noncomputable section

structure SquareWeights where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  l : ℕ
  ha : 0 < a
  hb : 0 < b
  hp : 0 < p
  hq : 0 < q
  hl : 0 < l

def SquareWeights.total (W : SquareWeights) := W.p+W.q+W.l

def SquareWeights.height (W : SquareWeights) (x y : ℝ) :=
  horizontalWeight W.a W.b W.total x y

def SquareWeights.mass (W : SquareWeights) (D x y : ℝ) :=
  3*(W.a:ℝ)*x + 2*W.b*y + W.total*D

def graphScale (k : ℕ) := ((1+4^k:ℕ):ℝ)

theorem graphScale_pos (k : ℕ) : 0 < graphScale k := by unfold graphScale; positivity

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    (H : PolarizedModel P) (u v : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ)

def squareLeft :=
  signedFamily (H.orbitFamily k) (H.orbitEnd k u.val) σ W.a W.p

def squareRight :=
  splitFamily (H.orbitFamily k) (H.orbitEnd k u.val) W.a W.q

def squareBase :=
  signedBase (orbitPair P k) (H.orbitEnd k v.val) σ W.b W.l

def squareIndex (U : Set (A × A)) :=
  (squareLeft H u W σ k).indexValue (squareRight H u W k) U

theorem endFamily_regular : (H.orbitEnd k u.val).RegularOn (orbitPair P k) := by
  have h := H.orbitEnd_regular (geoAlgEnd H u) k
  rwa [geoAlgEnd_eq] at h

def squareTrace (S : Set A) : ℝ :=
  W.mass (projectiveDegree P S) (firstDegree (P ∘ u.val) P S) (firstDegree (P ∘ v.val) P S)

theorem orbit_trace_formula {S : Set A} (hi : @IsIrreducible A (zariski P) S)
    (hr : 0 < dimension P S) :
    ((H.orbitWeight u.val v.val W.a W.b W.total k).trace (orbitPair P k) S : ℝ) =
      graphScale k ^ dimension P S * squareTrace H u v W S := by
  have h := H.orbitWeight_trace W.a W.b W.total (geoAlgEnd H u) (geoAlgEnd H v) hi hr k
  rw [geoAlgEnd_eq,geoAlgEnd_eq] at h
  unfold graphScale squareTrace SquareWeights.mass
  rw [h]
  push_cast
  rfl

theorem squareBase_nonzero : ∀ x, squareBase H v W σ k x ≠ 0 :=
  signedBase_ne σ W.b W.l (orbitPair_nonzero H.nonzero k)

theorem squareBase_closed : projectivelyClosed (squareBase H v W σ k) :=
  signedBase_closed σ W.b W.l (orbitPair_nonzero H.nonzero k)
    (endFamily_regular H v k) (H.orbitPair_signedRegular k) (H.orbitPair_closed k) W.hl

theorem squareBase_family :
    sectionFamily (squareBase H v W σ k) (squareBase_nonzero H v W σ k) =
      signedFamily (H.orbitFamily k) (H.orbitEnd k v.val) σ W.b W.l :=
  signedBase_family σ W.b W.l (orbitPair_nonzero H.nonzero k) (squareBase_nonzero H v W σ k)

end
end Bogomolov

