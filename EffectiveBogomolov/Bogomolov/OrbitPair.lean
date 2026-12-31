import Bogomolov.ArithGraphLimit
import Bogomolov.MetricPowerGraph
import Bogomolov.ArithBiEvaluation

/-! The graph of iterated doubling, its section spaces, and its
coefficient-free degree scaling. -/
namespace Bogomolov
open Filter Set
noncomputable section
variable {A I J F : Type*} [Field F]

theorem series_hilbert_eq [Fintype I] [Fintype J] {P : A → I → F} {Q : A → J → F}
    (h : linearSeries P = linearSeries Q) :
    hilbert (locusIdeal P univ) = hilbert (locusIdeal Q univ) := by
  funext n
  rw [← powerRank_hilbert,← powerRank_hilbert,powerRank_series,powerRank_series,h]

variable [AddCommGroup A] [Fintype I] {P : A → I → F}

def orbitPair (P : A → I → F) (k : ℕ) :=
  diagonalSeries (fun x => P ((2^k:ℕ) • x)) P

omit [Fintype I] in
theorem orbitPair_nonzero (hp : ∀ x, P x ≠ 0) (k : ℕ) :
    ∀ x, orbitPair P k x ≠ 0 :=
  diagonal_nonzero (fun _ => hp _) hp

variable [IsAlgClosed F] (H : KummerPresentation P)

include H

theorem KummerPresentation.regular_multiple (k : ℕ) :
    RegularSeries P (fun x => P ((2^k:ℕ) • x)) (4^k) := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  choose c hc he using fun x => L.orbit hL x k
  refine fun x => ⟨c,hc x,fun i => ?_⟩
  have h : c * (fun x => P ((2^k:ℕ) • x) i) = fun x => L.orbitSeries P k x i :=
    funext fun x => (congrFun (he x) i).symm
  rw [h]
  exact L.orbit_le P k (coordinate_section _ i)

theorem KummerPresentation.orbitPair_closed (k : ℕ) :
    projectivelyClosed (orbitPair P k) :=
  metricSeries_closed (H.regular_multiple k) H.closed (fun _ => H.nonzero _)

theorem KummerPresentation.orbitPair_topology (k : ℕ) :
    zariski (orbitPair P k) = zariski P :=
  metricSeries_topology (H.regular_multiple k) (fun _ => H.nonzero _)

theorem KummerPresentation.orbitPair_regular (k : ℕ) :
    RegularSeries P (orbitPair P k) (4^k+1) :=
  (H.regular_multiple k).diagonal (RegularSeries.refl _)

omit [Fintype I] [IsAlgClosed F] in
theorem KummerPresentation.orbitPair_inverse (k : ℕ) :
    RegularSeries (orbitPair P k) P 1 :=
  (RegularSeries.refl _).pad (fun _ => H.nonzero _)

theorem KummerPresentation.orbitPair_degree {S : Set A} (hS : S.Nonempty) (k : ℕ) :
    dimension (orbitPair P k) S = dimension P S ∧
      projectiveDegree (orbitPair P k) S = ((1+4^k:ℕ):ℤ)^dimension P S * projectiveDegree P S := by
  have he : linearSeries (arith_slice (orbitPair P k) S) = linearSeries (curveGraph P S k) := by
    change linearSeries (diagonalSeries (doubledCoords P S k) (fun x : S => P x)) = _
    rw [curveGraph,linearSeries_diagonal,linearSeries_diagonal,mul_comm]
  have hh := series_hilbert_eq he
  have hh' := (arith_restrict_hilbert (orbitPair P k) S).symm.trans hh
  rw [dimension,projectiveDegree,hh']
  exact H.graph_degree hS k

theorem KummerPresentation.orbitPair_endo {u : AddMonoid.End A} {d : ℕ}
    (h : RegularSeries P (P ∘ u) d) (k : ℕ) :
    ∃ b, RegularSeries (orbitPair P k) (orbitPair P k ∘ u) b :=
  ⟨_,((H.orbitPair_inverse k).trans h).trans ((H.orbitPair_regular k).pull u)⟩

end
end Bogomolov

