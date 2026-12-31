import Bogomolov.OrbitPolynomial
import Bogomolov.ArithFamilyParallelogram
import Bogomolov.ArithFamilyDegree
import Bogomolov.CanonicalComparison

/-! The height and first mixed degree of a tensor family on the
doubling graph. The parallelogram cost is uniform in the iterate. -/
namespace Bogomolov
open Set Filter
noncomputable section

variable {I A F : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} (H : PolarizedModel P)

def PolarizedModel.orbitFamily (k : ℕ) : SectionFamily A F :=
  sectionFamily (orbitPair P k) (orbitPair_nonzero H.nonzero k)

def PolarizedModel.orbitEnd (k : ℕ) (u : A →+ A) : SectionFamily A F :=
  (H.orbitFamily k).pull u

theorem PolarizedModel.orbitFamily_eq (k : ℕ) :
    H.orbitFamily k =
      (sectionFamily P H.nonzero).pull (fun x => (2^k:ℕ) • x) + sectionFamily P H.nonzero := by
  rw [sectionFamily_pull,← sectionFamily_diagonal]
  rfl

theorem PolarizedModel.orbitFamily_regular (k : ℕ) :
    (H.orbitFamily k).RegularOn (orbitPair P k) :=
  sectionFamily_self _

theorem PolarizedModel.orbitFamily_recovers (k : ℕ) :
    (H.orbitFamily k).Recovers (orbitPair P k) :=
  sectionFamily_recovers _

variable [IsAlgClosed F] [CharZero F] (u : GeoAlgebraicEnd P)

theorem PolarizedModel.orbitEnd_regular (k : ℕ) :
    (H.orbitEnd k u.toAddMonoidHom).RegularOn (orbitPair P k) := by
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  obtain ⟨e,h'⟩ := H.orbitPair_endo (u := u.toAddMonoidHom) h k
  rw [orbitEnd,orbitFamily,sectionFamily_pull]
  exact sectionFamily_regular _ h'

theorem PolarizedModel.orbitEnd_trace {S : Set A}
    (hi : @IsIrreducible A (zariski P) S) (hr : 0 < dimension P S) (k : ℕ) :
    (H.orbitEnd k u.toAddMonoidHom).trace (orbitPair P k) S =
      ((1+4^k:ℕ):ℤ)^dimension P S * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  rw [orbitEnd,orbitFamily,sectionFamily_pull,sectionFamily_trace]
  exact orbitPair_firstDegree H u hi hr k

variable [Algebra.IsAlgebraic ℚ F]

omit [IsAlgClosed F] in
theorem PolarizedModel.uniform_parallelogram :
    ∃ C : ℝ, ∀ k, (H.orbitFamily k).Parallelogram C := by
  obtain ⟨C,hC⟩ := H.parallelogram_bound
  refine ⟨C+C,fun k => ?_⟩
  let f : A →+ A := {
    toFun := fun x => (2^k:ℕ) • x
    map_zero' := smul_zero _
    map_add' := fun _ _ => smul_add _ _ _ }
  rw [H.orbitFamily_eq]
  exact (hC.pull f).add hC

theorem PolarizedModel.orbit_height_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k x,
      (H.orbitFamily k).height x ≤ ((1+4^k:ℕ):ℝ)*canonical P 1 x + B := by
  obtain ⟨C,hC⟩ := H.canonical_bounded
  have hc := (abs_nonneg _).trans (hC 0)
  refine ⟨C+C,add_nonneg hc hc,fun k x => ?_⟩
  have h₁ := (abs_le.mp (hC ((2^k:ℕ) • x))).1
  have h₂ := (abs_le.mp (hC x)).1
  rw [H.smul,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm k,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num] at h₁
  rw [H.orbitFamily_eq,SectionFamily.height_add,SectionFamily.height_pull,
    sectionFamily_height,sectionFamily_height,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  linarith

end
end Bogomolov

