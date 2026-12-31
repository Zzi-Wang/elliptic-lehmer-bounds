import Bogomolov.MetricEmbedMean
import Bogomolov.MetricComplexFiber

/-! Evaluation of a continuous archimedean perturbation at every
algebraic point. One constant bounds the height variation over all
fields of definition; the normalized averages are independent of the
chosen field and the representatives. -/

open NumberField IntermediateField
namespace Bogomolov
noncomputable section

variable {I A F L M : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} {D : ProjectiveMetricModel P K m}
    [Field L] [NumberField L] [Field M] [NumberField M]
    (W : ArchMetricWeight D)

def ArchMetricWeight.heightOver (ι : K →+* L) {x : I → L} (hx : x ≠ 0) :=
  (D.lift.map ι).globalHeight x + metricPointVariation W.weight ι hx

theorem ArchMetricWeight.heightOver_extension (ι : K →+* L) (ρ : L →+* M)
    {x : I → L} (hx : x ∈ D.cone ι) :
    W.heightOver (ρ.comp ι) (show ρ ∘ x ≠ 0 by simpa [Function.ne_iff] using hx.1) =
      W.heightOver ι hx.1 := by
  rw [ArchMetricWeight.heightOver,ArchMetricWeight.heightOver,
    metricPointVariation_extension W.weight ι ρ hx.1,← QuarticLift.map_comp,
    QuarticLift.global_map _ ρ (D.valid ι hx)]

theorem ArchMetricWeight.heightOver_scale (ι : K →+* L)
    {x : I → L} (hx : x ∈ D.cone ι) {c : L} (hc : c ≠ 0) :
    W.heightOver ι (smul_ne_zero hc hx.1) = W.heightOver ι hx.1 := by
  rw [ArchMetricWeight.heightOver,ArchMetricWeight.heightOver,
    metricPointVariation_scale W.weight ι hx.1 hc,QuarticLift.global_scale _ (D.valid ι hx) hc]

omit [Algebra.IsAlgebraic ℚ F] [NumberField L] in
theorem ProjectiveMetricModel.aligned_mem (ι : K →+* L)
    {x : I → L} (hx : x ∈ D.cone ι) (σ : L →+* ℂ) :
    embeddedPoint (alignedEmbedding ι σ) hx.1 ∈
      D.variety (InfinitePlace.mk (σ.comp ι)).embedding := by
  rw [embeddedPoint,D.mk_mem,← alignedEmbedding_restrict ι σ]
  exact (D.map_iff ι _ x).mpr hx

variable [NumberField K] [IsAlgClosed F] (H : PolarizedModel P)

omit [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem ArchMetricWeight.heightOver_self {x : I → K} (hx : x ≠ 0) :
    W.heightOver (RingHom.id K) hx = D.lift.twistedHeight W.weight hx := by
  rw [ArchMetricWeight.heightOver,metricPointVariation_self]
  rfl

include H in
theorem ArchMetricWeight.heightOver_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ι : K →+* L, ∀ x ∈ D.cone ι,
      ∀ hx : x ≠ 0, |W.heightOver ι hx - (D.lift.map ι).globalHeight x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := W.bounded H
  refine ⟨C,hC,fun ι x hx hne => ?_⟩
  rw [ArchMetricWeight.heightOver,add_sub_cancel_left]
  exact embeddingMean_bound fun σ => hb _ _ (D.aligned_mem ι hx σ)

def metricPointField (K : IntermediateField ℚ F) (x : I → F) := K ⊔ fieldOfCoords x

instance metricPointField_nf (x : I → F) : NumberField (metricPointField K x) := by
  have : FiniteDimensional ℚ (metricPointField K x) := finiteDimensional_sup _ _
  exact {}

def metricPointCoords (K : IntermediateField ℚ F) (x : I → F) : I → metricPointField K x :=
  fun i => inclusion (F := metricPointField K x) le_sup_right (coords x i)

omit [Algebra.IsAlgebraic ℚ F] [NumberField K] [IsAlgClosed F] in
theorem ProjectiveMetricModel.algebraic_point (D : ProjectiveMetricModel P K m) (a : A) :
    metricPointCoords K (P a) ∈ D.cone
      (inclusion (F := metricPointField K (P a)) le_sup_left).toRingHom := by
  rw [← D.map_iff _ (metricPointField K (P a)).val.toRingHom]
  exact D.point a

def ArchMetricWeight.algebraicHeight (a : A) :=
  W.heightOver (inclusion (F := metricPointField K (P a)) le_sup_left).toRingHom
    (D.algebraic_point a).1

omit [Algebra.IsAlgebraic ℚ F] [NumberField K] [IsAlgClosed F] in
theorem ArchMetricWeight.heightOver_congr {ι ρ : K →+* L} (e : ι = ρ)
    {x y : I → L} (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) :
    W.heightOver ι hx = W.heightOver ρ hy := by
  subst ρ y
  rfl

omit [IsAlgClosed F] in
theorem ArchMetricWeight.algebraicHeight_eq (a : A) {E : IntermediateField ℚ F}
    [NumberField E] (h : K ≤ E) {x : I → E} (hx : E.val.toRingHom ∘ x = P a) :
    W.algebraicHeight a = W.heightOver (inclusion h).toRingHom
      (show x ≠ 0 by intro e; rw [e] at hx; exact D.rigid.1.1 a hx.symm) := by
  have he : metricPointField K (P a) ≤ E := by
    refine sup_le h (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i,rfl⟩
    rw [← hx]
    exact (x i).property
  let j := (inclusion he).toRingHom
  have e : j ∘ metricPointCoords K (P a) = x :=
    funext fun i => Subtype.ext (congrFun hx.symm i)
  have hv := W.heightOver_extension _ j (D.algebraic_point a)
  unfold ArchMetricWeight.algebraicHeight
  exact hv.symm.trans (W.heightOver_congr rfl e _ _)

include H in
theorem ArchMetricWeight.algebraicHeight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, |W.algebraicHeight a - canonical P 1 a| ≤ C := by
  obtain ⟨C,hC,hb⟩ := W.bounded H
  refine ⟨C,hC,fun a => ?_⟩
  let E := metricPointField K (P a)
  let h : K ≤ E := le_sup_left
  let x := metricPointCoords K (P a)
  have hc := (D.height H.toKummerPresentation a 1 h (x := x) rfl).2
  rw [Nat.cast_one,div_one] at hc
  rw [ArchMetricWeight.algebraicHeight,ArchMetricWeight.heightOver,hc]
  change |(D.lift.map (inclusion h).toRingHom).globalHeight x + _ -
    (D.lift.map (inclusion h).toRingHom).globalHeight x| ≤ _
  rw [add_sub_cancel_left]
  exact embeddingMean_bound fun σ => hb _ _ (D.aligned_mem _ (D.algebraic_point a) σ)

end
end Bogomolov
