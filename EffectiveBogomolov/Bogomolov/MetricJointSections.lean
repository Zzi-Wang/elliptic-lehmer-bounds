import Bogomolov.MetricJointPresentation
import Bogomolov.OrbitIndex
import Bogomolov.ArithFamilyLine

/-! Tensor coordinates for the curve-index interpolation. Repetitions
in the index set correspond exactly to powers of section families. -/

open Set
open scoped Pointwise
namespace Bogomolov
noncomputable section

variable {I A Y F ι : Type*} [Field F] [Fintype I] [AddCommGroup A] [AddCommGroup Y]
    {P : A → I → F} (H : PolarizedModel P)

omit [AddCommGroup Y] in
theorem metricFamily_sections (f : ι → SectionFamily Y F) (s : Finset ι) :
    (∑ i ∈ s, f i).sections = ∏ i ∈ s, (f i).sections := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,SectionFamily.sections_zero,Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,SectionFamily.sections_add,ih,Finset.prod_insert hi]

variable [Fintype ι]

theorem metricJoint_sections (u : ι → Y →+ A) :
    sectionFamily (metricJoint P u) (metricJoint_nonzero u H.nonzero) =
      ∑ i, (sectionFamily P H.nonzero).pull (u i) := by
  apply SectionFamily.ext
  rw [sectionFamily_sections,metricFamily_sections]
  simp_rw [sectionFamily_pull H.nonzero,sectionFamily_sections]
  ext g
  rw [Set.mem_fintype_prod]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨fun i y => P (u i y) (w i),fun i => mem_range_self (w i),?_⟩
    funext y
    rw [Finset.prod_apply]
    rfl
  · rintro ⟨f,hf,rfl⟩
    choose w hw using fun i => (show ∃ j, (fun y => P (u i y) j) = f i from hf i)
    refine ⟨w,funext fun y => ?_⟩
    rw [Finset.prod_apply]
    exact Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => congrFun (hw i) y

def metricPairMap (a : Bool) : A × A →+ A :=
  if a then AddMonoidHom.fst A A else AddMonoidHom.snd A A

def metricSignMap (σ : Bool) : A × A →+ A :=
  if σ then AddMonoidHom.fst A A + AddMonoidHom.snd A A
  else AddMonoidHom.fst A A - AddMonoidHom.snd A A

abbrev MetricSlotIndex (a d r : ℕ) := Fin a ⊕ (Fin d × Bool) ⊕ (Fin r × Bool)

def metricSlotMap (u : A →+ A) (σ : Bool) (a d r : ℕ) : MetricSlotIndex a d r → A × A →+ A :=
  Sum.elim (fun _ => u.comp (metricSignMap σ))
    (Sum.elim (fun i => u.comp (metricPairMap i.2)) (fun j => metricPairMap j.2))

abbrev MetricJointIndex (a d r : ℕ) := MetricSlotIndex a d r × Bool

def metricOrbitMap (k : ℕ) (u : Y →+ A) (b : Bool) := if b then (2^k:ℕ) • u else u

def metricJointMap (k : ℕ) (u : A →+ A) (σ : Bool) (a d r : ℕ)
    (i : MetricJointIndex a d r) : A × A →+ A :=
  metricOrbitMap k (metricSlotMap u σ a d r i.1) i.2

omit [Fintype I] in
theorem metricJointMap_rows (P : A → I → F) (k : ℕ) (u : A →+ A) (σ : Bool)
    (a d : ℕ) {r : ℕ} (hr : 0 < r) :
    MetricRows (segreSquare P) (metricJoint P (metricJointMap k u σ a d r)) := by
  let i : Fin r := ⟨0,hr⟩
  exact metricJoint_rows _ _ (i := (Sum.inr (Sum.inr (i,true)),false))
    (j := (Sum.inr (Sum.inr (i,false)),false)) (by simp) rfl rfl


theorem metricOrbitMap_sum (k : ℕ) (u : Y →+ A) :
    (∑ b : Bool, (sectionFamily P H.nonzero).pull (metricOrbitMap k u b)) =
      (H.orbitFamily k).pull u := by
  rw [Fintype.sum_bool,H.orbitFamily_eq k,SectionFamily.pull_add,SectionFamily.pull_comp]
  rfl

theorem metricJointMap_sections (k : ℕ) (u : A →+ A) (σ : Bool) (a d r : ℕ) :
    sectionFamily (metricJoint P (metricJointMap k u σ a d r))
      (metricJoint_nonzero _ H.nonzero) =
      a • (H.orbitEnd k u).signed σ + d • (H.orbitEnd k u).split +
        r • (H.orbitFamily k).split := by
  rw [metricJoint_sections H,Fintype.sum_prod_type]
  simp_rw [metricJointMap,metricOrbitMap_sum H]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [metricSlotMap,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Fintype.sum_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [add_assoc]
  unfold PolarizedModel.orbitEnd SectionFamily.split
  cases σ <;> simp only [SectionFamily.signed,ite_true,ite_false,Bool.false_eq_true,
    SectionFamily.plus,SectionFamily.minus,SectionFamily.pull_comp] <;> rfl


def metricNodeA (W : SquareWeights) (i : ℕ) := i * W.a

def metricNodeD (W : SquareWeights) (N i : ℕ) := (2*N-i) * W.a

def metricNodeR (W : SquareWeights) (N i : ℕ) := i * W.p + (2*N-i) * W.q

abbrev MetricNodeIndex (W : SquareWeights) (N i : ℕ) :=
  MetricJointIndex (metricNodeA W i) (metricNodeD W N i) (metricNodeR W N i)

def metricNodeSize (W : SquareWeights) (N : ℕ) := 8*N*(W.a+W.p+W.q)

theorem metricNodeR_lower (W : SquareWeights) (N i : ℕ) :
    2*N ≤ metricNodeR W N i := by
  have ha := Nat.le_mul_of_pos_right i W.hp
  have hb := Nat.le_mul_of_pos_right (2*N-i) W.hq
  unfold metricNodeR
  omega

theorem metricNodeSize_bound (W : SquareWeights) {N i : ℕ} (hi : i ≤ 2*N) :
    Fintype.card (MetricNodeIndex W N i) ≤ metricNodeSize W N := by
  unfold MetricNodeIndex MetricJointIndex MetricSlotIndex
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  simp only [Fintype.card_bool,metricNodeA,metricNodeD,metricNodeR,metricNodeSize]
  have ht : i + (2*N-i) = 2*N := by omega
  have h := Nat.sub_le (2*N) i
  nlinarith [congrArg (fun x => x*W.a) ht,Nat.mul_le_mul_right W.p hi,
    Nat.mul_le_mul_right W.a h,Nat.mul_le_mul_right W.q h]

def metricNodeMap (k : ℕ) (u : A →+ A) (σ : Bool) (W : SquareWeights) (N i : ℕ) :=
  metricJointMap k u σ (metricNodeA W i) (metricNodeD W N i) (metricNodeR W N i)

variable [IsAlgClosed F] [CharZero F] [DecidableEq I] [Algebra.IsAlgebraic ℚ F]

theorem metricNode_sections (u : geoEndRing H) (σ : Bool) (W : SquareWeights) (k N i : ℕ) :
    sectionFamily (metricJoint P (metricNodeMap k u.val σ W N i))
      (metricJoint_nonzero _ H.nonzero) =
    (squareLeft H u W σ k).line (squareRight H u W k) N i := by
  unfold metricNodeMap
  refine (metricJointMap_sections H k u.val σ (metricNodeA W i) (metricNodeD W N i)
    (metricNodeR W N i)).trans ?_
  simp only [SectionFamily.line,squareLeft,squareRight,signedFamily,splitFamily,
    metricNodeA,metricNodeD,metricNodeR,smul_add,add_smul,mul_smul]
  abel

end
end Bogomolov
