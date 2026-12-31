import SchemeBridge.LocalMoment
import Bogomolov.ArithMomentCut
import Bogomolov.MetricOrbitValues
import Bogomolov.ArchPeriods

/-! Arithmetic flags and analytic tests on their complex fibers, with
the same denominator at each extension of a given place. -/
open Bogomolov Set NumberField MeasureTheory Module Filter Topology
noncomputable section
namespace SchemeBridge

variable {A I F ι : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P) (h : ActionField H K)
    {S T : Set A} {U : Set (A × A)} {r k l l' : ℕ} {ε δ : ℝ}
    (a : ArithAbove K)

theorem arith_locus_mass (ht : IntegralProper P T) :
    geoMass (archFiberModel H a.place) (D.archAxes H a.place) (h.placeLocus a.place a.over T) =
      (projectiveDegree P T:ℝ) := by
  have hj := h.placeLocus_proper a.place a.over ht
  rw [metric_cycle_real_degree (archFiberModel H a.place) _ (D.arch_doubling H a.place)
    _ (D.archAxes_inner H a.place) hj.closed hj.integral,h.placeLocus_degree]

theorem arith_orbit_mass (hr : dimension P S = 1+r)
    (hf : ProjectiveFlag (orbitPair P k) S T r l) (ht : IntegralProper P T) :
    geoMass (archFiberModel H a.place) (D.archAxes H a.place) (h.placeLocus a.place a.over T) =
      (l:ℝ) * graphScale k ^ r * (projectiveDegree P S:ℝ) := by
  rw [arith_locus_mass D H h a ht,(hf.orbit_degree H hr).2]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,graphScale]

theorem arith_orbit_close (hs : IntegralProper P S) (hK : ConeOver (fun x : S => P x) K)
    (hr : dimension P S = 1+r) (hf : ProjectiveFlag (orbitPair P k) S T r l)
    (ht : IntegralProper P T) (G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P))
    (he : GeoOrbitApprox D H h S T G k l r δ) (i : ι) :
    let b := D.archAxes H a.place
    let M := archFiberModel H a.place
    let X := (geoExtension (archFiberEmbedding a.place)).subvar H.toKummerPresentation S
    let Y := h.placeLocus a.place a.over T
    |geoCutMoment M b Y (G a.place i) / (metricCellMeasure M b Y).real univ -
      geoCutMoment M b X (G a.place i) /
        ((dimension P S:ℝ) * (metricCellMeasure M b X).real univ)| ≤ δ := by
  have hD : 0 < (projectiveDegree P S:ℝ) := Int.cast_pos.mpr
    (projectiveDegree_pos _ H.nonzero hs.integral.1)
  have hM := arith_locus_mass D H h a hs
  rw [arith_cell_mass,h.placeLocus_dimension,hr,h.placeLocus_eq a.place a.over hK] at hM
  have hC := arith_orbit_mass D H h a hr hf ht
  rw [← metricCellMeasure_mass _ _ ((h.placeLocus_dimension a.place a.over T).trans
    (hf.orbit_degree H hr).1)] at hC
  have hh := he a i
  rw [h.placeLocus_eq a.place a.over hK] at hh
  dsimp only
  rw [hr]
  exact arith_orbit_normalize hD hM hC hh

variable {D H} {hs : IntegralProper P S} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j) {f : InfinitePlace K → archEuclidean P → ℝ}
    (hf : ∀ v, Trig (D.sample H hs v).periods (f v)) (σ : Bool) (n : ℕ) (t : ℝ)

def SpectralPair.curveEstimate (T : Set A) (f : InfinitePlace K → archEuclidean P → ℝ)
    (n : ℕ) (t δ : ℝ) (a : ArithAbove K) :=
  let G := archFiberModel H a.place
  let b := D.archAxes H a.place
  let X := (geoExtension (archFiberEmbedding a.place)).subvar H.toKummerPresentation S
  let Y := h.placeLocus a.place a.over T
  let r := (dimension P S:ℝ)
  let x := (R.left.scale n:ℝ)^2
  let W := R.weights n
  let L := D.realRepresentation H a.place (R.left.op n)
  let M := D.realRepresentation H a.place (R.right.op n)
  |metricMomentForm G b Y (f a.place) L M W (W.a*x*t) -
    metricProjectedForm
      (r⁻¹ • metricProjection G b X (f a.place))
      (r⁻¹ • metricProjection G b X (fun z => f a.place z ^ 2))
      (metricMean G b X (f a.place)) (r⁻¹ * metricLaplacian G b X (f a.place))
      L M W (W.a*x*t)| ≤ δ

def SpectralPair.pairTests (σ : Bool) (f : InfinitePlace K → archEuclidean P → ℝ)
    (n : ℕ) (t : ℝ) (v : InfinitePlace K) (_ : Unit) :=
  let W := R.weights n
  metricMixedTest (D.realRepresentation H v (R.left.op n)) σ W
    (W.a*(R.left.scale n:ℝ)^2*t) (f v)

include hf in
theorem SpectralPair.lineClose_of_approx (hr : dimension P S = 1+r)
    (hT : IntegralProper P T) (hU : IntegralProper (segreSquare P) U)
    (h₁ : ProjectiveFlag (orbitPair P k) S T r l) (hl : 0 < l')
    (h₂ : GeoSquareApprox D H h T U (R.right.op n) (R.weights n) σ
      (R.pairTests σ f n t) k l' δ)
    (h₃ : ∀ a, R.curveEstimate h T f n t δ a)
    (hε : (projectiveDegree P S:ℝ)^2 * (δ+δ) /
      horizontalScale (R.weights n) ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2) ≤ ε) :
    R.lineClose h σ (fun v => metricSquareWeight (f v) (f v)) t (R.localMoment f t n)
      n k l l' U ε := by
  intro v τ he
  let a : ArithAbove K := ⟨v,τ,he⟩
  have hb (z) : D.realRepresentation H v (R.right.op n)
      (geoImag (archFiberModel H v).toKummerPresentation (D.archAxes H v) z) =
      geoImag (archFiberModel H v).toKummerPresentation (D.archAxes H v)
        (D.realRepresentation H v (R.right.op n) z) := by
    rw [geoImag_apply,geoImag_apply,D.rotation_formula,D.rotation_formula,D.end_rotation]
  have hD : 0 < (projectiveDegree P S:ℝ) := Int.cast_pos.mpr
    (projectiveDegree_pos _ H.nonzero hs.integral.1)
  have hx : 0 < (R.left.scale n:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (R.left.positive n)) 2
  have hy : 0 < (R.right.scale n:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (R.right.positive n)) 2
  have hf' := hf v
  rw [D.sample_periods] at hf'
  have hq := arith_moment_cut (archFiberModel H v) (D.archAxes H v)
    (h.placeLocus_proper v he hT)
    ((h.placeLocus_dimension v he T).trans (h₁.orbit_degree H hr).1)
    (h.placeSquare_proper v he hU) (D.archAxes_hermitian H v) hf'
    (D.realRepresentation H v (R.left.op n)) _ hb σ (R.weights n) t h₁.pos hl hx hy hD
    (arith_orbit_mass D H h a hr h₁ hT) (h₂ a ()) (h₃ a)
  rw [hr]
  exact hq.trans hε

include hf in
theorem SpectralPair.curveEstimate_radius [NumberField K]
    (hK : ConeOver (fun x : S => P x) K)
    (hr : dimension P S = 1+r) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (k l : ℕ) (T : Set A),
      IntegralProper P T → ProjectiveFlag (orbitPair P k) S T r l →
      GeoOrbitApprox D H h S T (fun v => metricOrbitTests (f v)) k l r η →
      ∀ a, R.curveEstimate h T f n t δ a := by
  let B := fun v : InfinitePlace K => geoExtension (archFiberEmbedding v)
  have hd (v) : 0 < dimension ((B v).coords H.toKummerPresentation)
      ((B v).subvar H.toKummerPresentation S) := by
    rw [(B v).dimension_eq,hr]
    omega
  choose η hη hclose using fun v => metricMomentForm_close (archFiberModel H v)
    (D.archAxes H v) ((B v).proper H.toKummerPresentation hs) (hd v)
    (hf v).smooth.continuous
    (D.realRepresentation H v (R.left.op n)) (D.realRepresentation H v (R.right.op n))
    (R.weights n) ((R.weights n).a*(R.left.scale n:ℝ)^2*t) hδ
  obtain ⟨v,hv⟩ := Finite.exists_min η
  refine ⟨η v,hη v,fun k l T ht h₁ h₂ a => ?_⟩
  have hm := hclose a.place _ (h.placeLocus_proper a.place a.over ht)
    ((h.placeLocus_dimension a.place a.over T).trans (h₁.orbit_degree H hr).1)
  rw [(B a.place).dimension_eq H.toKummerPresentation S] at hm
  exact hm fun i =>
    (arith_orbit_close D H h a hs hK hr h₁ ht _ h₂ i).trans (hv _)

include hf in
theorem SpectralPair.lineSlices_tolerances [NumberField K]
    (hK : ConeOver (fun x : S => P x) K)
    (hr : dimension P S = 1+r) (hε : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ (k l l' : ℕ) (T : Set A) (U : Set (A × A)) (c c' : ℝ),
      IntegralProper P T → IntegralProper (segreSquare P) U →
      SparseFlag (orbitPair P k) S T r l c →
      SparseFlag (squareBase H (R.right.op n) (R.weights n) σ k) (T ×ˢ T) U 1 l' c' →
      c ≤ 1 → c' ≤ 1 →
      GeoOrbitApprox D H h S T (fun v => metricOrbitTests (f v)) k l r η →
      GeoSquareApprox D H h T U (R.right.op n) (R.weights n) σ (R.pairTests σ f n t) k l' δ →
      R.lineSlices h σ (fun v => metricSquareWeight (f v) (f v)) t (R.localMoment f t n) r n k ε := by
  let d := (projectiveDegree P S:ℝ)
  let L := horizontalScale (R.weights n) ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)
  have hd : 0 < d := Int.cast_pos.mpr (projectiveDegree_pos _ H.nonzero hs.integral.1)
  have hL : 0 < L := arith_horizontalScale_pos _ (pow_pos (Nat.cast_pos.mpr (R.left.positive n)) 2)
    (pow_pos (Nat.cast_pos.mpr (R.right.positive n)) 2)
  let δ := ε * L / (2*d^2)
  have hδ : 0 < δ := by unfold δ;positivity
  have he : d^2 * (δ+δ) / L ≤ ε := by
    apply le_of_eq
    unfold δ
    field_simp
    ring
  obtain ⟨η,hη,hh⟩ := R.curveEstimate_radius h hf n t hK hr hδ
  refine ⟨η,δ,hη,hδ,fun k l l' T U c c' ht hu h₁ h₂ hc hc' ha hb =>
    ⟨T,U,l,l',c,c',h₁,h₂,hc,hc',ht.closed,hu.closed,?_⟩⟩
  exact R.lineClose_of_approx h hf σ n t hr ht hu h₁.flag h₂.flag.pos hb
    (hh k l T ht h₁.flag ha) he

end SchemeBridge
end
