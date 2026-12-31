import SchemeBridge.GeneralSection
import Bogomolov.PointsDegree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set Filter MvPolynomial Bogomolov MeasureTheory
noncomputable section
namespace SchemeBridge
variable {I A : Type*} [Fintype I] (P : A → I → ℂ) (S : Set A)

def multiSlice {m : ℕ} (t : Fin m → I → ℂ) :=
  {x ∈ S | ∀ j, eval (P x) (hyperForm (t j)) = 0}

def distinctLines (u v : I → ℂ) : Prop :=
  ∃ i j, u i * v j ≠ u j * v i

omit [Fintype I] in
theorem distinctLines_of_sep (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)
    {x y : A} (h : x ≠ y) : distinctLines (P x) (P y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn y)
  have hh : P x ≠ (P x i / P y i) • P y := by
    intro he
    apply h
    refine hs _ _ _ (fun h0 => hn x ?_) he
    rw [he,h0,zero_smul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hh
  refine ⟨j,i,fun he => hj ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,he]

omit [Fintype I] in
theorem distinctLines_open {Y : Type*} [TopologicalSpace Y] {u v : Y → I → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    IsOpen {y | distinctLines (u y) (v y)} := by
  unfold distinctLines
  simp_rw [ofPred_exists]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro j
  apply isOpen_ne_fun <;> fun_prop

def sampleCone (z : I → ℂ) := ∀ f ∈ equations (fun x : S => P x), eval z f = 0

omit [Fintype I] in
theorem sampleCone_closed : IsClosed {z | sampleCone P S z} := by
  unfold sampleCone
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval f) continuous_const

abbrev Tuples (I : Type*) (m k : ℕ) := (Fin m → I → ℂ) × (Fin k → I → ℂ)

def incidenceSet (m k : ℕ) : Set (Tuples I m k) :=
  {z | (∀ i, sampleCone P S (z.2 i)) ∧ ∀ i j, eval (z.2 i) (hyperForm (z.1 j)) = 0}

def tupleOpen (I : Type*) (m k : ℕ) : Set (Tuples I m k) :=
  {z | (∀ i, z.2 i ≠ 0) ∧ ∀ i j, i ≠ j → distinctLines (z.2 i) (z.2 j)}

theorem incidence_closed (m k : ℕ) : IsClosed (incidenceSet P S m k) := by
  unfold incidenceSet
  rw [ofPred_and]
  apply IsClosed.inter
  · simp_rw [ofPred_forall]
    apply isClosed_iInter
    intro i
    have he : Continuous (fun z : Tuples I m k => z.2 i) := by fun_prop
    exact (sampleCone_closed P S).preimage he
  · simp_rw [ofPred_forall,hyperForm_eval]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop)
      continuous_const

omit [Fintype I] in
theorem tuple_open (I : Type*) (m k : ℕ) : IsOpen (tupleOpen I m k) := by
  unfold tupleOpen
  rw [ofPred_and]
  apply IsOpen.inter
  · simp_rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) continuous_const
  · simp_rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => distinctLines_open (by fun_prop) (by fun_prop)

theorem incidence_measurable (m k : ℕ) :
    MeasurableSet (Prod.fst '' (incidenceSet P S m k ∩ tupleOpen I m k)) := by
  let U := incidenceSet P S m k ∩ tupleOpen I m k
  have hl : IsLocallyClosed U := (incidence_closed P S m k).isLocallyClosed.inter
    (tuple_open I m k).isLocallyClosed
  have := hl.locallyCompactSpace
  have h : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨u,hu,he⟩ := h.image continuous_fst
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hu n).measurableSet

theorem measurable_multiSlice_embeddings (hc : projectivelyClosed P)
    (hz : @IsClosed A (zariski P) S) (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)
    (m k : ℕ) :
    MeasurableSet {t : Fin m → I → ℂ | Nonempty (Fin k ↪ multiSlice P S t)} := by
  suffices he : {t : Fin m → I → ℂ | Nonempty (Fin k ↪ multiSlice P S t)} =
      Prod.fst '' (incidenceSet P S m k ∩ tupleOpen I m k) by
    rw [he]; exact incidence_measurable P S m k
  ext t
  constructor
  · rintro ⟨e⟩
    refine ⟨(t,fun i => P (e i)),⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,rfl⟩
    · exact fun i _ h => h.2 ⟨(e i), (e i).prop.1⟩
    · exact fun i j => (e i).prop.2 j
    · exact fun _ => hn _
    · exact fun i j h => distinctLines_of_sep P hn hs
        (fun hh => h (e.injective (Subtype.ext hh)))
  · rintro ⟨⟨t,v⟩,⟨⟨hh,hv⟩,⟨hne,hsep⟩⟩,rfl⟩
    choose x c h0 he using fun i : Fin k =>
      closed_locus hc hz (v i) (hne i) (hh i)
    have hmem (i : Fin k) : (x i).val ∈ multiSlice P S t := by
      refine ⟨(x i).prop,fun j => ?_⟩
      have h : eval (v i) (hyperForm (t j)) = 0 := hv i j
      rw [he,(hyperForm_degree _).eval_smul] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (h0 _))
    refine ⟨⟨fun i => ⟨_,hmem i⟩,fun i j hij => ?_⟩⟩
    by_contra h
    have hy : (x i).val = (x j).val := congrArg (fun z : multiSlice P S t => z.val) hij
    obtain ⟨a,b,hab⟩ := hsep i j h
    apply hab
    change v i a * v j b = v i b * v j a
    rw [he,he]
    simp only [Pi.smul_apply,smul_eq_mul,hy]
    ring

end SchemeBridge
end
