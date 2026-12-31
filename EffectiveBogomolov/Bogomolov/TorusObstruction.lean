import Bogomolov.HeatEstimate
import Bogomolov.Statement
import Bogomolov.GraphArea

/-! Combining the heat and geometric estimates. Cycle lifts and covariance
are the inputs to this implication. Their construction on actual models
is in SchemeBridge.ArchimedeanLift and SchemeBridge.ArithSlices. -/
namespace Bogomolov
open MeasureTheory Module Real Set
open scoped ENNReal
noncomputable section
variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]

/-- The full periodic lift of a cycle containing the support of the sample.
The two masses are unnormalized geometric degrees. -/
structure CycleLift (M : TorusSample E X ι κ) (g d : ℕ) (vol deg : ℝ) where
  Z : Set E
  closed : IsClosed Z
  periodic : ∀ y ∈ M.periods, ∀ x, y + x ∈ Z ↔ x ∈ Z
  contains : ∀ x, M.p x ∈ Z
  σ : Measure E
  localFinite : IsFiniteMeasureOnCompacts σ
  inv : VAddInvariantMeasure M.periods E σ
  cell : IsAddFundamentalDomain M.periods M.D σ
  finite : σ M.D ≠ ∞
  frames : E → Fin (2*d) → E
  stat : Stationary σ frames
  regular : Z ⊆ closure {z | RegularDensity σ d z}
  ambient : (g.factorial : ℝ) * volume.real M.D = vol
  mass : (d.factorial : ℝ) * σ.real M.D = deg

variable [Nontrivial E] {g d : ℕ} {vol deg μ R t : ℝ}

theorem CycleLift.gap {M : TorusSample E X ι κ} (Z : CycleLift M g d vol deg)
    (dim : finrank ℝ E = 2*g) (hg : 0 < g) (hd : d < g)
    (hv : 0 < vol) (hdeg : 0 < deg)
    (ht : 0 < t) (scale : t^2 = (1/ratio vol deg (g-d))/(36*π*(g:ℝ)^2))
    (time : R^2 = t^2/(16*g)) : 1 ≤ M.gap R (distanceTest Z.Z t) := by
  have := Z.localFinite
  have := Z.inv
  have ha := Nat.sub_pos_of_lt hd
  have hδ := ratio_pos (g-d) hv hdeg
  have hq := periodic_tube_volume M.cell Z.cell Z.finite dim hg
    (Nat.add_sub_of_le hd.le).symm ht Z.closed
    (fun _ hz => Z.stat.ball_lower (Z.regular hz) (by positivity)) M.vol
  rw [Z.mass,Z.ambient,← ratio_power ha hv hdeg,scale] at hq
  have hb := hq.trans (tube_small ha (Nat.cast_pos.mpr hg) hδ)
  have hne : Z.Z.Nonempty := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure M.ρ
    exact ⟨_,Z.contains (Classical.arbitrary X)⟩
  have hcell := distanceTest_cell M.vol hne ht
  have hheat := distanceTest_heat M.ρ M.hp Z.contains dim ht
    (R := R) (by rw [time]; exact le_of_eq (by field_simp; norm_num))
  unfold TorusSample.gap
  linarith

variable [DecidableEq ι] (M : V → TorusSample E X ι κ) (w : V → ℝ)

theorem PlaceCovariance.obstruction (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (dim : finrank ℝ E = 2*g) (hg : 0 < g) (hd : d < g)
    {r : ℕ} (hr : r ≤ g) (hm : 0 ≤ μ)
    (hc : PlaceCovariance M w q g r μ)
    (hv : 0 < vol) (hdeg : 0 < deg) (Z : ∀ v, CycleLift (M v) g d vol deg) :
    baseConstant g / ratio vol deg (g-d) ≤ μ := by
  let δ := ratio vol deg (g-d)
  have hδ : 0 < δ := ratio_pos _ hv hdeg
  have hg' : 0 < (g:ℝ) := by positivity
  let t := √((1/δ)/(36*π*(g:ℝ)^2))
  let R := √(t^2/(16*g))
  have ht : 0 < t := by unfold t; positivity
  have hR : 0 < R := by unfold R; positivity
  have hscale : t^2 = (1/δ)/(36*π*(g:ℝ)^2) := sq_sqrt (by positivity)
  have htime : R^2 = t^2/(16*g) := sq_sqrt (by positivity)
  let f (v : V) := distanceTest (Z v).Z t
  have hsep (v : V) : 1 ≤ (M v).gap R (f v) := (Z v).gap dim hg hd hv hdeg ht hscale htime
  have n : (Fintype.card ι : ℝ) = 2*g := by
    have : Nonempty V := by
      by_contra! h
      simp [Finset.univ_eq_empty] at hws
    have hl : Fintype.card ι = 2*g := (finrank_eq_card_basis (M (Classical.arbitrary V)).b.toBasis).symm.trans dim
    exact_mod_cast hl
  have hupper := hc.heat_continuous M w hw hws hq hQ (by exact_mod_cast hg)
    (Nat.cast_nonneg _) (by exact_mod_cast hr) hm n hR
    (f := f) (fun _ => distanceTest_continuous _ _)
    (fun v _ hy => distanceTest_periodic ((Z v).periodic _ hy) t)
    (fun _ => distanceTest_bound _ _)
  apply tube_to_height hm hg' hδ
  rw [← hscale,← htime]
  calc
    1 = ∑ v, w v := hws.symm
    _ ≤ ∑ v, w v * (M v).gap R (f v) :=
      Finset.sum_le_sum fun v _ => le_mul_of_one_le_right (hw v) (hsep v)
    _ ≤ _ := hupper.trans (by gcongr; norm_num)


/-- Geometric reduction only. This conclusion uses the projective heights,
degrees, Zariski topology and minimum constructed from P. Its remaining
inputs include the actual lifts and the arithmetic covariance inequality. -/
theorem projective_reduction {A F J : Type*} [AddCommGroup A] [Field F] [IsAlgClosed F]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype J] {P : A → J → F}
    (H : PolarizedModel P) {S : Set A} (hS : IntegralProper P S)
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (dim : finrank ℝ E = 2 * ambientDim P)
    (Z : ∀ Y : candidates P S, ∀ v, CycleLift (M v) (ambientDim P) (dimension P Y.val)
      (geomDegree P 1 Set.univ) (geomDegree P 1 Y.val))
    (hc : PlaceCovariance M w q (ambientDim P) (dimension P S) (minimumHeight P 1 S))
    {m : ℕ} (hm : 0 < m) :
    ObstructionBound P m S ∧ DegreeBound P m S := by
  suffices h : ObstructionBound P m S from ⟨h,degree_corollary H hm hS h⟩
  apply obstruction_reduce_integral H hm hS
  obtain ⟨Y,hY⟩ := H.delta_attained Nat.one_pos hS
  unfold ObstructionBound
  rw [hY]
  exact hc.obstruction M w hw hws hq hQ dim (Nat.zero_lt_of_lt (H.dim_lt hS))
    (H.dim_lt Y.prop.2) (H.dim_lt hS).le (minimumHeight_nonneg H 1 hS)
    (H.degree_pos Nat.one_pos H.integral.1) (H.degree_pos Nat.one_pos Y.prop.2.integral.1)
    (Z Y)

end
end Bogomolov
