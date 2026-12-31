import Bogomolov.MetricArchVertical

/-! The vertical metric on the product of two copies of the descended
variety. A trigonometric test is a continuous function on the quotient
torus, so its value is independent of all lifts. Pullback along a
continuous map to the torus gives the required metric on the product. -/

open NumberField Topology
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Γ : AddSubgroup E}

def torusFunction (Γ : AddSubgroup E) (f : E → ℝ) (z : E ⧸ Γ) :=
  f (QuotientAddGroup.mk_surjective z).choose

theorem Trig.torusFunction_mk {f : E → ℝ} (hf : Trig Γ f) (y : E) :
    torusFunction Γ f (QuotientAddGroup.mk y) = f y := by
  let h := QuotientAddGroup.mk_surjective (QuotientAddGroup.mk y : E ⧸ Γ)
  have he : h.choose - y ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp h.choose_spec
  exact (congrArg f (sub_add_cancel h.choose y)).symm.trans (hf.periodic he y)

theorem Trig.torusFunction_continuous {f : E → ℝ} (hf : Trig Γ f) :
    Continuous (torusFunction Γ f) := by
  rw [(QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff]
  exact hf.smooth.continuous.congr fun y => (hf.torusFunction_mk y).symm

variable {I A F : Type*} [Fintype I] [Field F] [CharZero F] [AddCommGroup A]
    {P : A → I → F} {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m)

structure ArchMetricWeight (D : ProjectiveMetricModel P K m) where
  weight : InfinitePlace K → Projectivization ℂ (I → ℂ) → ℝ
  continuous : ∀ v, ContinuousOn (weight v) (D.variety v.embedding)

variable {D} (W : ArchMetricWeight D)

def ArchMetricWeight.square (v : InfinitePlace K)
    (p q : Projectivization ℂ (I → ℂ)) := W.weight v p * W.weight v q

def ArchMetricWeight.unitNorm (v : InfinitePlace K)
    (p q : Projectivization ℂ (I → ℂ)) (z : ℂ) :=
  verticalNorm (NormedField.toAbsoluteValue ℂ) (W.square v p q) z

theorem ArchMetricWeight.unit_log (v : InfinitePlace K)
    (p q : Projectivization ℂ (I → ℂ)) :
    -Real.log (W.unitNorm v p q 1) = W.square v p q := verticalNorm_one _ _

theorem ArchMetricWeight.unit_continuous (v : InfinitePlace K) (z : ℂ) :
    ContinuousOn (fun a => W.unitNorm v a.1 a.2 z)
      (D.variety v.embedding ×ˢ D.variety v.embedding) := by
  have h : ContinuousOn (fun a => W.square v a.1 a.2)
      (D.variety v.embedding ×ˢ D.variety v.embedding) :=
    ((W.continuous v).comp (s := D.variety v.embedding ×ˢ D.variety v.embedding)
      continuous_fst.continuousOn (fun _ hx => hx.1)).mul
      ((W.continuous v).comp (s := D.variety v.embedding ×ˢ D.variety v.embedding)
      continuous_snd.continuousOn (fun _ hx => hx.2))
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.neg)

theorem ArchMetricWeight.square_bounded (v : InfinitePlace K)
    {C : ℝ} (hC : ∀ p ∈ D.variety v.embedding, |W.weight v p| ≤ C)
    {p q : Projectivization ℂ (I → ℂ)} (hp : p ∈ D.variety v.embedding)
    (hq : q ∈ D.variety v.embedding) : |W.square v p q| ≤ C^2 := by
  rw [ArchMetricWeight.square,abs_mul,sq]
  exact mul_le_mul (hC p hp) (hC q hq) (abs_nonneg _) ((abs_nonneg _).trans (hC p hp))

variable [Algebra.IsAlgebraic ℚ F]

theorem ArchMetricWeight.twist_continuous (v : InfinitePlace K)
    (s : Module.Dual ℂ (I → ℂ)) :
    ContinuousOn (fun p => D.lift.twistedFiber W.weight v p (s.domRestrict p.submodule))
      (D.variety v.embedding) :=
  (D.linear_continuous _ (NormedField.toAbsoluteValue ℂ) continuous_norm s).mul
    (Real.continuous_exp.comp_continuousOn (W.continuous v).neg)

def ArchMetricWeight.productSection (v : InfinitePlace K) (s t : Module.Dual ℂ (I → ℂ))
    (p q : Projectivization ℂ (I → ℂ)) :=
  let B := (D.lift.map v.embedding).fiberNorm (NormedField.toAbsoluteValue ℂ)
  B p (s.domRestrict p.submodule) * B q (t.domRestrict q.submodule) * W.unitNorm v p q 1

theorem ArchMetricWeight.productSection_continuous (v : InfinitePlace K)
    (s t : Module.Dual ℂ (I → ℂ)) :
    ContinuousOn (fun a => W.productSection v s t a.1 a.2)
      (D.variety v.embedding ×ˢ D.variety v.embedding) := by
  have h := D.linear_continuous v.embedding (NormedField.toAbsoluteValue ℂ) continuous_norm
  exact (((h s).comp (s := D.variety v.embedding ×ˢ D.variety v.embedding)
      continuous_fst.continuousOn (fun _ hx => hx.1)).mul
    ((h t).comp (s := D.variety v.embedding ×ˢ D.variety v.embedding)
      continuous_snd.continuousOn (fun _ hx => hx.2))).mul (W.unit_continuous v 1)

variable {X ι κ : Type*} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : InfinitePlace K → TorusSample E X ι κ)
    (u : ∀ v : InfinitePlace K, Projectivization ℂ (I → ℂ) → E ⧸ (M v).periods)
    (hu : ∀ v, ContinuousOn (u v) (D.variety v.embedding))
    (f : InfinitePlace K → E → ℝ) (hf : ∀ v, Trig (M v).periods (f v))

def trigWeight (hu : ∀ v, ContinuousOn (u v) (D.variety v.embedding))
    (hf : ∀ v, Trig (M v).periods (f v)) : ArchMetricWeight D where
  weight v p := torusFunction (M v).periods (f v) (u v p)
  continuous v := (hf v).torusFunction_continuous.comp_continuousOn (hu v)

omit [Algebra.IsAlgebraic ℚ F] in
theorem trigWeight_eval (v : InfinitePlace K) (p : Projectivization ℂ (I → ℂ))
    {y : E} (hy : u v p = QuotientAddGroup.mk y) :
    (trigWeight M u f hu hf).weight v p = f v y := by
  change torusFunction _ _ (u v p) = _
  rw [hy,(hf v).torusFunction_mk]

omit [Algebra.IsAlgebraic ℚ F] in
theorem trigWeight_unit (v : InfinitePlace K) (j : X → Projectivization ℂ (I → ℂ))
    (hj : ∀ x, u v (j x) = QuotientAddGroup.mk ((M v).p x)) (x y : X) :
    -Real.log ((trigWeight M u f hu hf).unitNorm v (j x) (j y) 1) =
      (M v).verticalLog (f v) x y := by
  rw [ArchMetricWeight.unit_log,ArchMetricWeight.square,
    trigWeight_eval _ _ hu _ hf _ _ (hj x),trigWeight_eval _ _ hu _ hf _ _ (hj y),
    TorusSample.verticalLog_eq]
  rfl

end
end Bogomolov
