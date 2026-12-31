import Bogomolov.MetricAlternating

/-! The normalized covolume of every integral polarization is a positive
integer. The lattice and Euclidean coordinates are both constructed
from the projective group and its canonical metric. -/

open MeasureTheory NumberField Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : polarizationSpace H ≃ₗ[ℝ] E) (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)

include hQ he in
theorem metric_covolume_integer :
    ∃ n : ℕ, 0 < n ∧ volume.real (geoCell H e) = (n:ℝ) := by
  obtain ⟨B,hB,_,hd⟩ := metric_period_matrix H Q e he hQ
  obtain ⟨k,hk⟩ := metric_alternating_integer_det B hB
  rw [hk,Int.cast_pow,abs_of_nonneg (sq_nonneg _)] at hd
  have h := (sq_eq_sq_iff_abs_eq_abs ..).mp hd
  have hp := geoCell_volume H e volume
  rw [abs_of_pos hp,← Int.cast_abs] at h
  have heq : volume.real (geoCell H e) = (k.natAbs:ℝ) := by
    rw [h,← Int.natCast_natAbs,Int.cast_natCast]
  exact ⟨k.natAbs,Nat.cast_pos.mp (hp.trans_eq heq),heq⟩

include hQ he in
theorem metric_covolume_lower : 1 ≤ volume.real (geoCell H e) := by
  obtain ⟨n,hn,h⟩ := metric_covolume_integer H Q hQ e he
  rw [h]
  exact_mod_cast (show 1 ≤ n from hn)

def metricPeriodVolume (hQ : Q.represents P) :=
  volume.real (geoCell H (canonicalCoordinates H Q hQ))

theorem metricPeriodVolume_integer :
    ∃ n : ℕ, 0 < n ∧ metricPeriodVolume H Q hQ = (n:ℝ) :=
  metric_covolume_integer H Q hQ _ (canonicalCoordinates_inner H Q hQ)

theorem metricPeriodVolume_lower : 1 ≤ metricPeriodVolume H Q hQ :=
  metric_covolume_lower H Q hQ _ (canonicalCoordinates_inner H Q hQ)

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {T : A → I → F} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel T K m) (U : PolarizedModel T) (v : InfinitePlace K)

abbrev archEuclidean (T : A → I → F) :=
  EuclideanSpace ℝ (Fin (2*ambientDim T))

omit [DecidableEq I] in
theorem archTangent_dimension (U : PolarizedModel T) (v : InfinitePlace K) :
    finrank ℝ (archTangent U v) = 2*ambientDim T := by
  refine (geoLie_real_rank (archFiberModel U v)).trans ?_
  exact congrArg (2 * ·) ((geoExtension (archFiberEmbedding v)).ambientDim_eq
    U.toKummerPresentation)

theorem ProjectiveMetricModel.arch_coordinates :
    ∃ e : archTangent U v ≃ₗ[ℝ] archEuclidean T, ∀ x y,
      ⟪e x,e y⟫ = canonicalLevi (archFiberModel U v) (D.lift.map v.embedding) x y :=
  metric_core_coordinates
    (canonicalRealCore (archFiberModel U v) _ (D.arch_doubling U v))
    (archTangent_dimension U v)

def ProjectiveMetricModel.archAxes : archTangent U v ≃ₗ[ℝ] archEuclidean T :=
  (D.arch_coordinates U v).choose

theorem ProjectiveMetricModel.archAxes_inner (x y : archTangent U v) :
    ⟪D.archAxes U v x,D.archAxes U v y⟫ =
      canonicalLevi (archFiberModel U v) (D.lift.map v.embedding) x y :=
  (D.arch_coordinates U v).choose_spec x y

def ProjectiveMetricModel.rotation : archEuclidean T ≃ₗᵢ[ℝ] archEuclidean T :=
  canonicalRotation (archFiberModel U v) (D.lift.map v.embedding) (D.archAxes U v)
    (D.archAxes_inner U v)

theorem ProjectiveMetricModel.rotation_sq (x : archEuclidean T) :
    D.rotation U v (D.rotation U v x) = -x :=
  canonicalRotation_sq _ _ _ (D.archAxes_inner U v) x

theorem ProjectiveMetricModel.period_pair (x y : archEuclidean T)
    (hx : x ∈ geoPeriods (archFiberModel U v) (D.archAxes U v))
    (hy : y ∈ geoPeriods (archFiberModel U v) (D.archAxes U v)) :
    ∃ n : ℤ, ⟪D.rotation U v x,y⟫ = (n:ℝ) :=
  metric_period_pair_integral _ _ _ (D.archAxes_inner U v) (D.arch_doubling U v) x y hx hy

theorem ProjectiveMetricModel.covolume_integer :
    ∃ n : ℕ, 0 < n ∧
      volume.real (geoCell (archFiberModel U v) (D.archAxes U v)) = (n:ℝ) :=
  metric_covolume_integer _ _ (D.arch_doubling U v) _ (D.archAxes_inner U v)


theorem ProjectiveMetricModel.rotation_apply (x : archTangent U v) :
    D.rotation U v (D.archAxes U v x) = D.archAxes U v (Complex.I • x) :=
  canonicalRotation_apply _ _ _ (D.archAxes_inner U v) x

theorem ProjectiveMetricModel.curvature_coordinates {s : MvPolynomial I ℂ} {d : ℕ}
    (hs : s.IsHomogeneous d) {a : archTangent U v}
    (hn : MvPolynomial.eval (D.cover U v a).val.rep s ≠ 0)
    (x y : archTangent U v) :
    let g := fun z => -Real.log
      ((D.lift.map v.embedding).sectionNorm complexValue d s (D.cover U v z))
    leviPair g a x y = d * ⟪D.archAxes U v x,D.archAxes U v y⟫ := by
  rw [D.archAxes_inner]
  unfold ProjectiveMetricModel.cover at hn
  rw [D.archHomeomorph_apply] at hn
  exact metricPotential_levi (archFiberModel U v) _ (D.arch_doubling U v) hs
    ((geo_projective_nonzero hs _).mp hn) x y

theorem ProjectiveMetricModel.curvature_form_coordinates {s : MvPolynomial I ℂ} {d : ℕ}
    (hs : s.IsHomogeneous d) {a : archTangent U v}
    (hn : MvPolynomial.eval (D.cover U v a).val.rep s ≠ 0)
    (x y : archTangent U v) :
    let g := fun z => -Real.log
      ((D.lift.map v.embedding).sectionNorm complexValue d s (D.cover U v z))
    leviPair g a (Complex.I • x) y = d * ⟪D.rotation U v (D.archAxes U v x),D.archAxes U v y⟫ := by
  rw [D.rotation_apply]
  exact D.curvature_coordinates U v hs hn _ _

end
end Bogomolov
