import Bogomolov.GeoTanSparseFlag

/-! A sparse Bertini section with one fixed positive integral weight
per monomial. The weights separate the diagonal terms at a point
with several maximal coordinates. All other coefficients have
modulus one in every archimedean embedding. -/
namespace Bogomolov
open Set MvPolynomial Filter
noncomputable section

abbrev ArithPowerIndex (I : Type*) [Fintype I] := Fin (Fintype.card (I × I))

def arithPowerBase (I : Type*) [Fintype I] := Fintype.card (I × I) + 1

def arithPowerWeight (I : Type*) [Fintype I] (t : ArithPowerIndex I) : ℕ := by
  classical
  exact if (geoPolarIndex I t).1 = (geoPolarIndex I t).2 then
    arithPowerBase I ^ (t.val+1) else 1

variable {I A F : Type*} [Fintype I] [Field F] {P : A → I → F} {S T : Set A} {n : ℕ}

theorem arithPowerWeight_pos (I : Type*) [Fintype I] (t : ArithPowerIndex I) :
    0 < arithPowerWeight I t := by
  unfold arithPowerWeight arithPowerBase
  split <;> positivity

def arithPowerSet (I F : Type*) [Fintype I] [Field F] (t : ArithPowerIndex I) :=
  (fun u => (arithPowerWeight I t : F) * u) '' geoUnity F

structure ArithPowerCut (P : A → I → F) (S T : Set A) (n : ℕ) where
  p : MvPolynomial I F
  coeff : ArithPowerIndex I → F
  phase : ∀ t, coeff t ∈ arithPowerSet I F t
  formula : p = geoCombination (geoPolarForms I F (n^2)) coeff
  degree : p.IsHomogeneous (n^2+1)
  vanish : ∀ y ∈ T, eval (P y) p = 0
  nonzero : ∃ y ∈ S, eval (P y) p ≠ 0
  subset : T ⊆ S
  sat : GradedSaturation (locusIdeal P S ⊔ Ideal.span {p}) (locusIdeal P T)
  integral : @IsIrreducible _ (zariski P) S

variable [CharZero F]

theorem arithPowerSet_infinite [IsAlgClosed F] (t : ArithPowerIndex I) :
    (arithPowerSet I F t).Infinite := by
  have h : (arithPowerWeight I t:F) ≠ 0 := Nat.cast_ne_zero.mpr (arithPowerWeight_pos I t).ne'
  exact geoUnity_infinite.image (Set.injOn_of_injective (mul_right_injective₀ h))

theorem ArithPowerCut.exists_cut [IsAlgClosed F]
    (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) S) (hs : @IsClosed _ (zariski P) S)
    (hd : 2 ≤ dimension P S) (n : ℕ) :
    ∃ T : Set A, @IsClosed _ (zariski P) T ∧ @IsIrreducible _ (zariski P) T ∧
      Nonempty (ArithPowerCut P S T n) := by
  obtain ⟨c,hc',_,hne,ht,hit,hz⟩ := geo_projective_bertini hc hn hi hs hd
    (geoPolarForms_full (n^2)) (geoPolarForms_homogeneous (n^2))
    (G := fun _ => True) (geo_general_all fun _ => trivial)
    (arithPowerSet I F) arithPowerSet_infinite
  exact ⟨_,ht,hit,⟨⟨_,c,hc',rfl,geo_form_combination (geoPolarForms_homogeneous _) c,
    fun _ hy => hy.2,hne,fun _ hy => hy.1,hz,hi⟩⟩⟩

variable [Algebra.IsAlgebraic ℚ F]

def arithPowerBudget (I F : Type*) [Fintype I] [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] :=
  (∑ t : ArithPowerIndex I, scalarHeight (arithPowerWeight I t:F)) +
    Real.log (Fintype.card (I × I))

def ArithPowerCut.cost (f : ArithPowerCut P S T n) :=
  (absHeight f.coeff + Real.log (Fintype.card (I × I))) / ((n^2+1:ℕ):ℝ)

theorem ArithPowerCut.flag (f : ArithPowerCut P S T n) (U : Set A) (l m : ℕ) (c : ℝ)
    (h : SparseFlag P T U l m c) :
    SparseFlag P S U (l+1) (m*(n^2+1)) (c+f.cost) := by
  obtain ⟨x,hx,he⟩ := f.nonzero
  refine SparseFlag.cut (w := geoPolarWords I (n^2)) (a := f.coeff)
    f.integral f.subset (Nat.succ_pos _) f.degree hx he f.sat ?_ h
  intro y _
  rw [f.formula,geoPolarForms_eval]

theorem ArithPowerCut.cost_le (f : ArithPowerCut P S T n) :
    f.cost ≤ arithPowerBudget I F / ((n^2+1:ℕ):ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply add_le_add _ le_rfl
  refine (absHeight_le_sum f.coeff).trans (Finset.sum_le_sum fun t _ => ?_)
  obtain ⟨u,⟨k,hk,hu⟩,hc⟩ := f.phase t
  have h₀ : scalarHeight (1:F) = 0 := by simpa using scalarHeight_pow (1:F) 0
  have hz := scalarHeight_pow u k
  rw [hu,h₀] at hz
  have h : scalarHeight u = 0 := (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
  rw [← hc]
  exact (scalarHeight_mul ..).trans_eq (by rw [h,add_zero])

theorem ArithPowerCut.eventually_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (S T : Set A) (f : ArithPowerCut P S T n), f.cost ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (arithPowerBudget I F / ε)
  filter_upwards [eventually_ge_atTop N] with n hn S T f
  apply f.cost_le.trans
  rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hε]
  exact hN.le.trans (Nat.cast_le.mpr (by nlinarith))

end
end Bogomolov
