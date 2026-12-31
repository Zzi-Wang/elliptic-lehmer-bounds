import Bogomolov.Statement
import Bogomolov.OrbitFamily
import Bogomolov.ArithHorizontalCost

/-! The split family dominating the horizontal terms on the curve
square. The two endomorphisms can coincide. -/
namespace Bogomolov
open Set Filter
open scoped Pointwise
noncomputable section
variable {I A F : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} (H : PolarizedModel P)
    (u v : A →+ A) (a b d : ℕ)

def PolarizedModel.orbitWeight (k : ℕ) :=
  (3*a) • H.orbitEnd k u + (2*b) • H.orbitEnd k v + d • H.orbitFamily k

theorem PolarizedModel.orbitWeight_recovers (hd : 0 < d) (k : ℕ) :
    (H.orbitWeight u v a b d k).Recovers (orbitPair P k) := by
  rw [orbitWeight,add_comm]
  exact ((H.orbitFamily_recovers k).smul hd).add _

variable [IsAlgClosed F] [CharZero F] (U V : GeoAlgebraicEnd P)

theorem PolarizedModel.orbitWeight_regular (k : ℕ) :
    (H.orbitWeight U.toAddMonoidHom V.toAddMonoidHom a b d k).RegularOn (orbitPair P k) :=
  (((H.orbitEnd_regular U k).smul _).add ((H.orbitEnd_regular V k).smul _)).add
    ((H.orbitFamily_regular k).smul _)

theorem PolarizedModel.orbitWeight_trace {S : Set A} (hi : @IsIrreducible A (zariski P) S)
    (hr : 0 < dimension P S) (k : ℕ) :
    (H.orbitWeight U.toAddMonoidHom V.toAddMonoidHom a b d k).trace (orbitPair P k) S =
      ((1+4^k:ℕ):ℤ)^dimension P S *
        (3*a*firstDegree (P ∘ U.toAddMonoidHom) P S +
          2*b*firstDegree (P ∘ V.toAddMonoidHom) P S + d*projectiveDegree P S) := by
  have hQ := orbitPair_nonzero H.nonzero k
  have hS : @IsIrreducible A (zariski (orbitPair P k)) S := by rw [H.orbitPair_topology];exact hi
  have hm := H.orbitPair_degree hi.1 k
  have hr' := hr.trans_eq hm.1.symm
  have ha := H.orbitEnd_regular U k
  have hb := H.orbitEnd_regular V k
  have hc := H.orbitFamily_regular k
  rw [orbitWeight,SectionFamily.trace_add ((ha.smul _).add (hb.smul _)) (hc.smul _) hQ hS hr',
    SectionFamily.trace_add (ha.smul _) (hb.smul _) hQ hS hr',
    SectionFamily.trace_smul ha hQ hS hr',SectionFamily.trace_smul hb hQ hS hr',
    SectionFamily.trace_smul hc hQ hS hr',H.orbitEnd_trace U hi hr,H.orbitEnd_trace V hi hr]
  have he : (H.orbitFamily k).trace (orbitPair P k) S =
      projectiveDegree (orbitPair P k) S := SectionFamily.trace_self hQ hS hr'
  rw [he,hm.2]
  push_cast
  ring

def horizontalWeight (a b d : ℕ) (p q : ℝ) := 3*(a:ℝ)*p + 2*b*q + d

def orbitUpper (a b d k : ℕ) (p q t B : ℝ) :=
  ((1+4^k:ℕ):ℝ) * horizontalWeight a b d p q * t + (3*(a:ℝ)+2*b+d) * B

variable [Algebra.IsAlgebraic ℚ F] {p q t B : ℝ}

omit [IsAlgClosed F] in
theorem PolarizedModel.orbitWeight_height
    (hP : ∀ k x, (H.orbitFamily k).height x ≤ ((1+4^k:ℕ):ℝ)*canonical P 1 x + B)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : ∀ x, canonical P 1 (u x) ≤ p * canonical P 1 x)
    (hv : ∀ x, canonical P 1 (v x) ≤ q * canonical P 1 x)
    (k : ℕ) (x : A) (hx : canonical P 1 x ≤ t) :
    (H.orbitWeight u v a b d k).height x ≤ orbitUpper a b d k p q t B := by
  let N : ℝ := ((1+4^k:ℕ):ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have h₁ : (H.orbitEnd k u).height x ≤ N*(p*t)+B := by
    rw [orbitEnd,SectionFamily.height_pull]
    exact (hP k _).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((hu x).trans (mul_le_mul_of_nonneg_left hx hp)) hN) le_rfl)
  have h₂ : (H.orbitEnd k v).height x ≤ N*(q*t)+B := by
    rw [orbitEnd,SectionFamily.height_pull]
    exact (hP k _).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((hv x).trans (mul_le_mul_of_nonneg_left hx hq)) hN) le_rfl)
  have h₃ := (hP k x).trans (add_le_add (mul_le_mul_of_nonneg_left hx hN) le_rfl)
  rw [orbitWeight,SectionFamily.height_add,SectionFamily.height_add,SectionFamily.height_smul,
    SectionFamily.height_smul,SectionFamily.height_smul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))).trans_eq ?_
  unfold orbitUpper horizontalWeight N
  push_cast
  ring

theorem PolarizedModel.orbitWeight_dense {S : Set A} (ht : t ∈ thresholds P 1 S)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : ∀ x, canonical P 1 (u x) ≤ p * canonical P 1 x)
    (hv : ∀ x, canonical P 1 (v x) ≤ q * canonical P 1 x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∃ T : Set S,
      @Dense S (subZariski (orbitPair P k) S) T ∧ ∀ x ∈ T,
      (H.orbitWeight u v a b d k).height x ≤ orbitUpper a b d k p q t B ∧
      absHeight (orbitPair P k x) ≤ ((1+4^k:ℕ):ℝ)*t + B := by
  obtain ⟨C,hC,h⟩ := H.orbit_height_le
  refine ⟨C,hC,fun k => ⟨{x : S | canonical P 1 x ≤ t},?_,fun x hx => ⟨?_,?_⟩⟩⟩
  · rw [subZariski,H.orbitPair_topology]
    exact ht
  · exact H.orbitWeight_height u v a b d h hp hq hu hv k x hx
  · have hc := h k x
    rw [orbitFamily,sectionFamily_height] at hc
    exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) le_rfl)

end
end Bogomolov

