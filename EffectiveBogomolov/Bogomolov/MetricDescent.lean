import Bogomolov.MetricAdelic

/-! The coefficient field is fixed once for the whole variety. Adjoining
the coordinates of a point then suffices for its entire doubling orbit.
The Green functions over this finite extension recover the canonical
height of the algebraic point for any chosen representative. -/

open Filter Topology NumberField IntermediateField
namespace Bogomolov
noncomputable section

variable {I F : Type*} [Fintype I] [Field F] [CharZero F] {m : ℕ}
    (Q : QuarticLift I F m)

def QuarticLift.coefficients (Q : QuarticLift I F m) := Sum.elim Q.coeff Q.inverse

def QuarticLift.baseField (Q : QuarticLift I F m) := fieldOfCoords Q.coefficients

def QuarticLift.baseModel (Q : QuarticLift I F m) : QuarticLift I Q.baseField m :=
  ⟨fun i => coords Q.coefficients (.inl i), fun j => coords Q.coefficients (.inr j)⟩

def QuarticLift.modelOver (Q : QuarticLift I F m)
    {K : IntermediateField ℚ F} (hK : Q.baseField ≤ K) : QuarticLift I K m :=
  Q.baseModel.map (inclusion hK).toRingHom

def QuarticLift.pointField (Q : QuarticLift I F m) (x : I → F) :=
  Q.baseField ⊔ fieldOfCoords x

def QuarticLift.pointModel (Q : QuarticLift I F m) (x : I → F) :
    QuarticLift I (Q.pointField x) m :=
  Q.modelOver (K := Q.pointField x) le_sup_left

def QuarticLift.pointCoords (Q : QuarticLift I F m) (x : I → F) : I → Q.pointField x :=
  fun i => inclusion (F := Q.pointField x) le_sup_right (coords x i)

omit [Fintype I] in
theorem QuarticLift.model_map {K : IntermediateField ℚ F} (hK : Q.baseField ≤ K) :
    (Q.modelOver hK).map K.val.toRingHom = Q := rfl

variable [Algebra.IsAlgebraic ℚ F]

instance QuarticLift.baseField_nf : NumberField Q.baseField :=
  fieldOfCoords_nf Q.coefficients

instance QuarticLift.pointField_nf (x : I → F) : NumberField (Q.pointField x) := by
  have : FiniteDimensional ℚ (Q.pointField x) := finiteDimensional_sup _ _
  exact {}

variable {A : Type*} [AddCommGroup A] {P : A → I → F} [IsAlgClosed F]

theorem KummerPresentation.height_decomposition (H : KummerPresentation P)
    (d : ℕ) {K : IntermediateField ℚ F} [NumberField K]
    (M : QuarticLift I K m) (hM : (M.map K.val.toRingHom).represents P)
    (x : A) {y : I → K} {c : F} (hc : c ≠ 0) (hy : K.val.toRingHom ∘ y = c • P x) :
    M.valid y ∧ canonical P d x = M.globalHeight y / d := by
  have hv : M.valid y := by
    rw [← M.valid_map_iff K.val.toRingHom,hy]
    exact (M.map _).valid_scale ((M.map _).valid_of_represents hM x) hc
  refine ⟨hv,tendsto_nhds_unique (H.limit d x) ?_⟩
  apply ((M.global_limit hv).div_const (d:ℝ)).congr'
  refine Eventually.of_forall fun n => ?_
  obtain ⟨a,ha,he⟩ := (M.map _).orbit hM x n
  have h : K.val.toRingHom ∘ (M.step^[n] y) = (c^(4^n)*a) • P ((2^n:ℕ) • x) := by
    rw [← M.iterate_map,hy,QuarticLift.iterate_scale,he,smul_smul]
  have hf : normalizedHeight (M.step^[n] y) = absHeight (P ((2^n:ℕ) • x)) := by
    rw [← absHeight_coe K]
    change absHeight (K.val.toRingHom ∘ (M.step^[n] y)) = _
    rw [h,absHeight_smul _ (mul_ne_zero (pow_ne_zero _ hc) ha)]
  dsimp only
  rw [hf]

theorem KummerPresentation.height_over_pointField (H : KummerPresentation P)
    (d : ℕ) (hQ : Q.represents P) (x : A) :
    (Q.pointModel (P x)).valid (Q.pointCoords (P x)) ∧
    canonical P d x = (Q.pointModel (P x)).globalHeight (Q.pointCoords (P x)) / d := by
  exact H.height_decomposition d (Q.pointModel (P x)) hQ x
    (one_ne_zero : (1:F) ≠ 0) (one_smul F (P x)).symm

/-- One and the same adelic system gives the height of every algebraic
point. The sum over finite places has finite support at each point. -/
theorem KummerPresentation.adelic_height (H : KummerPresentation P) (d : ℕ) :
    ∃ m, ∃ Q : QuarticLift I F m, Q.represents P ∧
    (∀ᶠ v : FinitePlace Q.baseField in cofinite,
      ∀ z, Q.baseModel.valid z → Q.baseModel.green v.val z = coordLog v.val z) ∧
    ∀ x : A, let M := Q.pointModel (P x)
             let y := Q.pointCoords (P x)
             M.valid y ∧ finiteLocalSupport (fun v => M.green v y) ∧
              canonical P d x = placeMean (fun v => M.green v y) / d := by
  obtain ⟨m,R,hR⟩ := H.quartic_lift
  refine ⟨m,R,hR,R.baseModel.model_outside,fun x => ?_⟩
  obtain ⟨hv,he⟩ := H.height_over_pointField R d hR x
  exact ⟨hv,(R.pointModel (P x)).green_support hv,he⟩

end
end Bogomolov
