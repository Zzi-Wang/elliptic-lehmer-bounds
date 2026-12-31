import Bogomolov.MetricModel

/-! The rigid metric on the descended variety at every place, including
the compatibility between evaluation on completed fibers and the
original absolute canonical height. -/

open Projectivization NumberField Filter IntermediateField MvPolynomial
namespace Bogomolov
noncomputable section
universe u

variable {I A F L : Type*} [Fintype I] [Field F] [CharZero F] [Field L]
    [AddCommGroup A] {m d : ℕ} {P : A → I → F} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel P K m) (σ : K →+* L)

theorem ProjectiveMetricModel.mk_mem {x : I → L} (hx : x ≠ 0) :
    Projectivization.mk L x hx ∈ D.variety σ ↔ x ∈ D.cone σ := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep L x hx
  change (Projectivization.mk L x hx).rep ∈ D.cone σ ↔ _
  have h : (a:L) • x = (Projectivization.mk L x hx).rep := ha
  rw [← h]
  refine ⟨fun hv => ?_,fun hv => D.scale σ hv a.ne_zero⟩
  simpa [inv_smul_smul₀ a.ne_zero] using D.scale σ hv (inv_ne_zero a.ne_zero)

theorem ProjectiveMetricModel.closed [TopologicalSpace L] [T2Space L] [IsTopologicalRing L] :
    IsClosed (D.variety σ) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have h : (Projectivization.mk' L) ⁻¹' D.variety σ =
      ⋂ p : D.family, {x : {x : I → L // x ≠ 0} |
        eval x.val (MvPolynomial.map σ (D.equations p)) = 0} := by
    ext x
    simp only [Set.mem_preimage,mk'_eq_mk,D.mk_mem,ProjectiveMetricModel.cone,
      Set.mem_iInter,Set.mem_ofPred]
    exact and_iff_right x.property
  rw [h]
  exact isClosed_iInter fun p => isClosed_eq
    ((MvPolynomial.map σ (D.equations p)).continuous_eval.comp continuous_subtypeVal)
    continuous_const

variable [Algebra.IsAlgebraic ℚ F]

theorem ProjectiveMetricModel.subset_locus :
    D.variety σ ⊆ (D.lift.map σ).locus :=
  fun _ h => D.valid σ h

theorem ProjectiveMetricModel.green_continuous [TopologicalSpace L] [IsTopologicalRing L]
    (w : AbsoluteValue L ℝ) (hw : Continuous w) :
    ContinuousOn ((D.lift.map σ).green w) (D.cone σ) :=
  ((D.lift.map σ).green_continuous _ hw).mono fun _ hx => D.valid σ hx

theorem ProjectiveMetricModel.section_continuous [TopologicalSpace L] [IsTopologicalRing L]
    (w : AbsoluteValue L ℝ) (hw : Continuous w)
    {s : MvPolynomial I L} (hs : s.IsHomogeneous d) :
    ContinuousOn ((D.lift.map σ).sectionNorm w d s) (D.variety σ) :=
  ((D.lift.map σ).sectionNorm_continuous w hw hs).mono (D.subset_locus σ)

theorem ProjectiveMetricModel.linear_continuous [TopologicalSpace L] [IsTopologicalRing L]
    (w : AbsoluteValue L ℝ) (hw : Continuous w) (s : Module.Dual L (I → L)) :
    ContinuousOn (fun p => (D.lift.map σ).fiberNorm w p (s.domRestrict p.submodule))
      (D.variety σ) :=
  ((D.lift.map σ).linear_norm_continuous w hw s).mono (D.subset_locus σ)

theorem ProjectiveMetricModel.completed_metric (v : AbsoluteValue K ℝ) :
    let ι := algebraMap K v.Completion
    let X := D.variety ι
    let Q := D.lift.atCompletion v
    IsClosed X ∧
    (∀ s : Module.Dual v.Completion (I → v.Completion), ContinuousOn
      (fun p => Q.fiberNorm (completedValue v) p (s.domRestrict p.submodule)) X) ∧
    (∀ e : ℕ, ∀ s : MvPolynomial I v.Completion, s.IsHomogeneous e →
      ContinuousOn (Q.sectionNorm (completedValue v) e s) X) ∧
    ∀ x ∈ D.cone ι, Q.green (completedValue v) (Q.step x) = 4 * Q.green (completedValue v) x :=
  ⟨D.closed _,D.linear_continuous _ _ (completedValue_continuous v),
    fun _ _ hs => D.section_continuous _ _ (completedValue_continuous v) hs,
    fun _ hx => (D.lift.atCompletion v).green_step _ (D.valid _ hx)⟩

variable [NumberField K]

theorem ProjectiveMetricModel.outside :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ (M : Type u) [Field M] (ι : K →+* M)
      (w : AbsoluteValue M ℝ), (∀ c, w (ι c) = v.val c) → ∀ x ∈ D.cone ι,
      (D.lift.map ι).weight w x = (coordNorm w x)⁻¹ := by
  filter_upwards [D.lift.good_outside] with v hv
  intro M _ ι w h x hx
  exact (D.lift.map ι).weight_good w (D.lift.good_map _ hv ι w h) (D.valid ι hx)

theorem ProjectiveMetricModel.point_field (a : A) :
    ∃ (E : IntermediateField ℚ F) (_ : NumberField E) (h : K ≤ E) (x : I → E),
      E.val.toRingHom ∘ x = P a ∧ x ∈ D.cone (inclusion h).toRingHom := by
  let E := K ⊔ fieldOfCoords (P a)
  have : FiniteDimensional ℚ E := finiteDimensional_sup _ _
  let h : K ≤ E := le_sup_left
  let x : I → E := fun i => inclusion (F := E) le_sup_right (coords (P a) i)
  refine ⟨E,{},h,x,rfl,?_⟩
  rw [← D.map_iff _ E.val.toRingHom]
  exact D.point a

variable [IsAlgClosed F]

omit [NumberField K] in
theorem ProjectiveMetricModel.height (H : KummerPresentation P) (a : A) (k : ℕ)
    {E : IntermediateField ℚ F} [NumberField E] (h : K ≤ E)
    {x : I → E} (hx : E.val.toRingHom ∘ x = P a) :
    let Q := D.lift.map (inclusion h).toRingHom
    Q.valid x ∧ canonical P k a = placeMean (fun v => Q.green v x) / k :=
  H.height_decomposition k (D.lift.map (inclusion h).toRingHom) D.rigid.1 a
    (one_ne_zero : (1:F) ≠ 0) (hx.trans (one_smul _ _).symm)

omit [NumberField K] in
theorem ProjectiveMetricModel.section_height (H : KummerPresentation P) (a : A) (k : ℕ)
    {E : IntermediateField ℚ F} [NumberField E] (h : K ≤ E)
    {x : I → E} (hx : E.val.toRingHom ∘ x = P a)
    {s : MvPolynomial I E} (hs : s.IsHomogeneous d) (he : eval x s ≠ 0) :
    let Q := D.lift.map (inclusion h).toRingHom
    let p := Projectivization.mk E x (D.height H a k h hx).1.1
    placeMean (fun v => -Real.log (Q.sectionNorm v d s p)) / k = d * canonical P k a := by
  obtain ⟨hv,hc⟩ := D.height H a k h hx
  dsimp only
  rw [(D.lift.map (inclusion h).toRingHom).sectionMean hs hv he,hc,mul_div_assoc]
  rfl


/-- A fixed descended model works at every completion and for every
algebraic point. Infinite places have the multiplicities in placeMean.
The logarithms of section norms give the same height by section_height. -/
theorem KummerPresentation.adelic_metric (H : KummerPresentation P) :
    ∃ (B : IntermediateField ℚ F) (_ : NumberField B) (n : ℕ)
      (M : ProjectiveMetricModel P B n),
      (∀ v : AbsoluteValue B ℝ, let ι := algebraMap B v.Completion
       IsClosed (M.variety ι) ∧ ∀ s : Module.Dual v.Completion (I → v.Completion),
         ContinuousOn (fun p => (M.lift.atCompletion v).fiberNorm (completedValue v)
           p (s.domRestrict p.submodule)) (M.variety ι)) ∧
      (∀ᶠ v : FinitePlace B in cofinite, ∀ x ∈ M.cone (algebraMap B v.val.Completion),
        (M.lift.atCompletion v.val).weight (completedValue v.val) x =
          (coordNorm (completedValue v.val) x)⁻¹) ∧
      ∀ a : A, ∃ (E : IntermediateField ℚ F) (_ : NumberField E) (h : B ≤ E) (x : I → E),
        let Q := M.lift.map (inclusion h).toRingHom
        E.val.toRingHom ∘ x = P a ∧ x ∈ M.cone (inclusion h).toRingHom ∧
        finiteLocalSupport (fun v => Q.green v x) ∧
        ∀ k : ℕ, canonical P k a = placeMean (fun v => Q.green v x) / k := by
  obtain ⟨B,hB,n,⟨M⟩⟩ := H.projectiveMetricModel
  refine ⟨B,hB,n,M,fun v => ⟨(M.completed_metric v).1,(M.completed_metric v).2.1⟩,
    ?_,fun a => ?_⟩
  · filter_upwards [M.lift.model_on_completions] with v hv
    exact fun x hx => hv x (M.valid _ hx)
  · obtain ⟨E,hE,h,x,hx,hx'⟩ := M.point_field a
    exact ⟨E,hE,h,x,hx,hx',(M.lift.map _).green_support (M.valid _ hx'),
      fun k => (M.height H a k h hx).2⟩

end
end Bogomolov
