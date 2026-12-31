import Bogomolov.OrbitIndex

/-! Horizontal index bound on the doubling model, before normalization. -/
namespace Bogomolov
open Set Filter
open scoped Pointwise
noncomputable section

def rawHorizontal (W : SquareWeights) (r k : ℕ) (D E x y t B C c c' : ℝ) :=
  let L := graphScale k
  (L^r*E)^2 * (sectionCost (r-1)
    (orbitUpper W.a W.b W.total k x y t B) r (L^r*E) (L^r*D) (L*t+B+c) +
    2*(W.a*C+W.b*C+c'))

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    (H : PolarizedModel P) (u v : geoEndRing H) (W : SquareWeights)
    {S : Set A} (hi : @IsIrreducible A (zariski P) S)
    {r : ℕ} (hr : dimension P S = 1+r) {x y t : ℝ}

def squareVolume (σ : Bool) (k : ℕ) (U : Set (A × A)) :=
  (squareLeft H u W σ k + squareRight H u W k).volume U

include hi hr in
theorem raw_horizontal_bound (ht : t ∈ thresholds P 1 S)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : ∀ z, canonical P 1 (u.val z) ≤ x * canonical P 1 z)
    (hv : ∀ z, canonical P 1 (v.val z) ≤ y * canonical P 1 z) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (σ : Bool) (k : ℕ) {T : Set A}
      {U : Set (A × A)} {m m' : ℕ} {c c' : ℝ},
      SparseFlag (orbitPair P k) S T r m c →
      SparseFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m' c' →
      squareVolume H u W σ k U ≤ m' * (m:ℝ)^2 *
        rawHorizontal W (1+r) k (projectiveDegree P S) (squareTrace H u v W S) x y t B C c c' := by
  obtain ⟨C,hC⟩ := H.uniform_parallelogram
  obtain ⟨B,hB,h⟩ := H.orbitWeight_dense u.val v.val W.a W.b W.total ht hx hy hu hv
  refine ⟨B,C,hB,(hC 0).nonneg,?_⟩
  intro σ k T U m m' c c' hf hl
  obtain ⟨Z,hZ,hZ'⟩ := h k
  have hM : (H.orbitEnd k u.val).Parallelogram C := (hC k).pull u.val
  have hN : (H.orbitEnd k v.val).Parallelogram C := (hC k).pull v.val
  obtain ⟨h₁,h₂⟩ := H.orbitPair_degree hi.1 k
  have hb := signed_horizontal (orbitPair_nonzero H.nonzero k)
    (H.orbitPair_closed k) (H.orbitPair_signedRegular k)
    (endFamily_regular H u k) (endFamily_regular H v k) hM hN
    W.hp W.hl hf hl (h₁.trans hr) hZ hZ'
  let e := (H.orbitWeight u.val v.val W.a W.b W.total k).trace (orbitPair P k) S
  change squareVolume H u W σ k U ≤ m' * (m:ℝ)^2 * (e:ℝ)^2 *
    (sectionCost r (orbitUpper W.a W.b W.total k x y t B) (↑(1+r:ℕ)) e
      (projectiveDegree (orbitPair P k) S) (graphScale k*t+B+c) + 2*(W.a*C+W.b*C+c')) at hb
  have he : (e:ℝ) = graphScale k ^ (1+r) * squareTrace H u v W S := by
    rw [← hr]
    exact orbit_trace_formula H u v W k hi (by omega)
  have hd : (projectiveDegree (orbitPair P k) S:ℝ) =
      graphScale k ^ (1+r) * projectiveDegree P S := by
    rw [h₂,hr,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    rfl
  rw [he,hd,mul_assoc (m' * (m:ℝ)^2)] at hb
  simpa only [rawHorizontal,Nat.add_sub_cancel_left] using hb

end
end Bogomolov

