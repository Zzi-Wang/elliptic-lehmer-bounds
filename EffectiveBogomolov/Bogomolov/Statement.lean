import Bogomolov.GeometricIndex

/-! A projective formulation of the target, with no analytic or intersection
hypotheses. The definitions of the assertions in this file are not proofs. -/
namespace Bogomolov
open scoped Pointwise
noncomputable section

variable {F A I : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} {S : Set A}

def transverse (P : A → I → F) (S : Set A) : Prop :=
  @Dense A (zariski P) (AddSubgroup.closure (S - S) : Set A)

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def minimumHeight (P : A → I → F) (m : ℕ) (S : Set A) : ℝ :=
  @essential S (subZariski P S) (fun x => canonical P m x)

def thresholds (P : A → I → F) (m : ℕ) (S : Set A) : Set ℝ :=
  {t | @Dense S (subZariski P S) {x : S | canonical P m x ≤ t}}

/-- The conclusion of Theorem 1 on a given projective model. -/
def ObstructionBound (P : A → I → F) (m : ℕ) (S : Set A) : Prop :=
  baseConstant (ambientDim P) / delta P m S ≤ minimumHeight P m S

/-- The degree consequence evaluated on the subvariety itself. -/
def DegreeBound (P : A → I → F) (m : ℕ) (S : Set A) : Prop :=
  baseConstant (ambientDim P) *
    (geomDegree P m Set.univ / geomDegree P m S) ^
      ((↑(ambientDim P - dimension P S) : ℝ)⁻¹) ≤ minimumHeight P m S

/-- Target proposition. An embedding with its addition-difference formulas
is obtained from a symmetric ample rational line bundle in SchemeBridge.Realization. -/
def EffectiveBogomolov (P : A → I → F) : Prop :=
  ∀ (_ : PolarizedModel P) (m : ℕ), 0 < m → ∀ S : Set A, IntegralProper P S →
    0 < dimension P S → transverse P S → ObstructionBound P m S

variable (E : PolarizedModel P) {m : ℕ}

include E in
theorem thresholds_nonempty (m : ℕ) (hS : IntegralProper P S) :
    (thresholds P m S).Nonempty :=
  E.dense_canonical m hS.closed hS.integral

include E in
theorem threshold_nonneg (hS : IntegralProper P S) {t : ℝ} (ht : t ∈ thresholds P m S) :
    0 ≤ t := by
  let _ : TopologicalSpace S := subZariski P S
  have : Nonempty S := hS.integral.1.to_subtype
  obtain ⟨x,hx⟩ := Dense.nonempty (show Dense {x : S | canonical P m x ≤ t} from ht)
  exact (E.nonneg m x).trans hx

include E in
theorem minimumHeight_le (hS : IntegralProper P S) {t : ℝ} (ht : t ∈ thresholds P m S) :
    minimumHeight P m S ≤ t :=
  csInf_le (show BddBelow (thresholds P m S) from
    ⟨0,fun _ h => threshold_nonneg E hS h⟩) ht

include E in
theorem minimumHeight_nonneg (m : ℕ) (hS : IntegralProper P S) :
    0 ≤ minimumHeight P m S :=
  le_csInf (thresholds_nonempty E m hS) (fun _ ht => threshold_nonneg E hS ht)

omit [IsAlgClosed F] in
include E in
theorem degree_corollary (hm : 0 < m) (hS : IntegralProper P S)
    (h : ObstructionBound P m S) : DegreeBound P m S := by
  have hg : 0 < ambientDim P := Nat.zero_lt_of_lt (E.dim_lt hS)
  exact degree_of_obstruction (E.degree_pos hm E.integral.1)
    (E.degree_pos hm hS.integral.1) (by unfold baseConstant; positivity)
    (E.delta_pos hm hS) (E.delta_le hm (S := S) ⟨S,Set.Subset.rfl,hS⟩) h

include E in
theorem obstruction_iff_each (hm : 0 < m) (hS : IntegralProper P S) :
    ObstructionBound P m S ↔ ∀ Z : candidates P S, ∀ t ∈ thresholds P m S,
      baseConstant (ambientDim P) / relativeDegree P m Z.val ≤ t := by
  constructor
  · intro h Z t ht
    have hg : 0 < ambientDim P := Nat.zero_lt_of_lt (E.dim_lt hS)
    exact (div_le_div_of_nonneg_left (by unfold baseConstant; positivity)
      (E.delta_pos hm hS) (E.delta_le hm Z)).trans
      (h.trans (minimumHeight_le E hS ht))
  · intro h
    obtain ⟨Z,hZ⟩ := E.delta_attained hm hS
    unfold ObstructionBound
    rw [hZ]
    exact le_csInf (thresholds_nonempty E m hS) (h Z)

omit [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
include E in
theorem relativeDegree_scale (hm : 0 < m) (hS : IntegralProper P S) :
    relativeDegree P m S = m * relativeDegree P 1 S := by
  have hdim := E.dim_lt hS
  have h := ratio_rescale (a := ambientDim P - dimension P S) (k := dimension P S)
    (Nat.sub_pos_of_lt hdim) (E.degree_pos hm E.integral.1) (E.degree_pos hm hS.integral.1)
    (Nat.cast_pos.mpr hm)
  have eq (Z : Set A) : (m:ℝ)^dimension P Z * geomDegree P m Z = geomDegree P 1 Z := by
    unfold geomDegree
    rw [Nat.cast_one,one_pow,div_one,mul_div_cancel₀ _ (by positivity)]
  rw [Nat.add_sub_of_le hdim.le,show ambientDim P = dimension P Set.univ from rfl,
    eq, eq] at h
  have he := (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mp h
  rw [mul_comm] at he
  exact he.symm

include E in
theorem obstruction_reduce_integral (hm : 0 < m) (hS : IntegralProper P S)
    (h : ObstructionBound P 1 S) : ObstructionBound P m S := by
  apply (obstruction_iff_each E hm hS).mpr
  intro Z t ht
  have ht' : (m:ℝ)*t ∈ thresholds P 1 S := by
    let _ : TopologicalSpace S := subZariski P S
    refine (show Dense {x : S | canonical P m x ≤ t} from ht).mono ?_
    intro x hx
    change canonical P m x ≤ t at hx
    change canonical P 1 x ≤ (m:ℝ)*t
    unfold canonical at hx ⊢
    rw [Nat.cast_one,div_one,mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp hx
  have hb := (obstruction_iff_each E (by decide : 0 < 1) hS).mp h Z _ ht'
  rw [relativeDegree_scale E hm Z.prop.2,mul_comm,div_mul_eq_div_div]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by rw [mul_comm]; exact hb)


/-- Equivalence with the geometric estimate for an individual
obstruction and a dense sublevel. The right side uses integral polarizations. -/
theorem effective_iff_dense (P : A → I → F) :
    EffectiveBogomolov P ↔ ∀ (_ : PolarizedModel P) (S : Set A), IntegralProper P S →
      0 < dimension P S → transverse P S → ∀ Z : candidates P S, ∀ t ∈ thresholds P 1 S,
        baseConstant (ambientDim P) / relativeDegree P 1 Z.val ≤ t := by
  constructor
  · exact fun h E S hS hd ht =>
      (obstruction_iff_each E Nat.one_pos hS).mp (h E 1 Nat.one_pos S hS hd ht)
  · exact fun h E _ hm S hS hd ht => obstruction_reduce_integral E hm hS
      ((obstruction_iff_each E Nat.one_pos hS).mpr (h E S hS hd ht))

end
end Bogomolov
