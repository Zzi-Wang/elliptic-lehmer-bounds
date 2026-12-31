import Bogomolov.MetricBaseChange
import Bogomolov.MetricRigidLift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A single number field of definition for the closed projective locus,
the quartic lift and the inverse-ideal certificate. The geometric cone
is cut out by finitely many descended homogeneous equations over that
field. At a completion the cone can contain points which are not defined
over any number field. -/

open MvPolynomial IntermediateField
namespace Bogomolov
noncomputable section

variable {I A F L M : Type*} [Field F] [CharZero F] [Field L] [Field M]
    {m : ℕ} {P : A → I → F} {K : IntermediateField ℚ F}

def equationCoords (s : Finset (MvPolynomial I F)) (z : Σ p : s, p.val.support) : F :=
  z.1.val.coeff z.2.val

def equationOver {s : Finset (MvPolynomial I F)}
    (h : fieldOfCoords (equationCoords s) ≤ K) (p : s) : MvPolynomial I K :=
  ∑ z : p.val.support, monomial z.val (inclusion h (coords (equationCoords s) ⟨p,z⟩))

theorem equationOver_map {s : Finset (MvPolynomial I F)}
    (h : fieldOfCoords (equationCoords s) ≤ K) (p : s) :
    MvPolynomial.map K.val.toRingHom (equationOver h p) = p.val := by
  unfold equationOver
  rw [map_sum]
  simp only [map_monomial]
  exact (Finset.sum_attach p.val.support (fun z => monomial z (p.val.coeff z))).trans
    p.val.as_sum.symm

variable [Fintype I] [AddCommGroup A]

structure ProjectiveMetricModel (P : A → I → F) (K : IntermediateField ℚ F) (m : ℕ) where
  lift : QuarticLift I K m
  rigid : (lift.map K.val.toRingHom).rigid P
  family : Finset (MvPolynomial I F)
  generates : finiteConeEquations P family
  equations : family → MvPolynomial I K
  descends : ∀ p, MvPolynomial.map K.val.toRingHom (equations p) = p.val

variable (D : ProjectiveMetricModel P K m)

theorem ProjectiveMetricModel.homogeneous (p : D.family) :
    ∃ n, (D.equations p).IsHomogeneous n := by
  obtain ⟨n,hn⟩ := (D.generates.1 p.property).1
  exact ⟨n,IsHomogeneous.of_map K.val.toRingHom.injective (by rw [D.descends]; exact hn)⟩

def ProjectiveMetricModel.cone (D : ProjectiveMetricModel P K m)
    (σ : K →+* L) : Set (I → L) :=
  {x | x ≠ 0 ∧ ∀ p : D.family, eval x (MvPolynomial.map σ (D.equations p)) = 0}

def ProjectiveMetricModel.variety (D : ProjectiveMetricModel P K m)
    (σ : K →+* L) : Set (Projectivization L (I → L)) :=
  {z | z.rep ∈ D.cone σ}

theorem ProjectiveMetricModel.scale (σ : K →+* L) {x : I → L} (hx : x ∈ D.cone σ)
    {c : L} (hc : c ≠ 0) : c • x ∈ D.cone σ := by
  refine ⟨smul_ne_zero hc hx.1,fun p => ?_⟩
  obtain ⟨n,hn⟩ := D.homogeneous p
  rw [(hn.map σ).eval_smul,hx.2,mul_zero]

theorem ProjectiveMetricModel.map_iff (σ : K →+* L) (τ : L →+* M) (x : I → L) :
    τ ∘ x ∈ D.cone (τ.comp σ) ↔ x ∈ D.cone σ := by
  have h : τ ∘ x ≠ 0 ↔ x ≠ 0 := by simp [Function.ne_iff]
  simp only [ProjectiveMetricModel.cone,Set.mem_ofPred,h,← MvPolynomial.map_map,
    ← MvPolynomial.map_eval,map_eq_zero]

theorem ProjectiveMetricModel.geometric_cone (τ : F →+* M) :
    D.cone (τ.comp K.val.toRingHom) = metricCone (fun a => τ ∘ P a) := by
  ext x
  rw [D.generates.extension]
  simp only [ProjectiveMetricModel.cone,Set.mem_ofPred,← MvPolynomial.map_map,D.descends]
  exact and_congr_right fun _ => ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h p.val p.property⟩

theorem ProjectiveMetricModel.original_cone :
    D.cone K.val.toRingHom = metricCone P :=
  D.geometric_cone (RingHom.id F)

theorem ProjectiveMetricModel.point (a : A) : P a ∈ D.cone K.val.toRingHom := by
  rw [D.original_cone]
  exact metricCone_mk D.rigid.1.1 a

variable [Algebra.IsAlgebraic ℚ F]

theorem field_extension_into [IsAlgClosed M] (σ : K →+* M) :
    ∃ τ : F →+* M, τ.comp K.val.toRingHom = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let f : F →ₐ[K] M := IsAlgClosed.lift
  exact ⟨f.toRingHom,RingHom.ext fun a => f.commutes a⟩

theorem field_extension_over (σ : K →+* L) :
    ∃ τ : F →+* AlgebraicClosure L,
      τ.comp K.val.toRingHom = (algebraMap L (AlgebraicClosure L)).comp σ :=
  field_extension_into _

theorem ProjectiveMetricModel.valid (σ : K →+* L) {x : I → L} (hx : x ∈ D.cone σ) :
    (D.lift.map σ).valid x := by
  obtain ⟨τ,hτ⟩ := field_extension_over σ
  let ρ := algebraMap L (AlgebraicClosure L)
  have h := (D.map_iff σ ρ x).mpr hx
  rw [← hτ,D.geometric_cone] at h
  rw [← QuarticLift.valid_map_iff _ ρ,QuarticLift.map_comp,← hτ,
    ← QuarticLift.map_comp]
  exact (D.lift.map _).valid_cone_map D.rigid.1 τ h

theorem ProjectiveMetricModel.step (σ : K →+* L) {x : I → L} (hx : x ∈ D.cone σ) :
    (D.lift.map σ).step x ∈ D.cone σ := by
  obtain ⟨τ,hτ⟩ := field_extension_over σ
  let ρ := algebraMap L (AlgebraicClosure L)
  have h := (D.map_iff σ ρ x).mpr hx
  rw [← hτ,D.geometric_cone] at h
  rw [← D.map_iff σ ρ,← QuarticLift.step_map,QuarticLift.map_comp,← hτ,
    ← QuarticLift.map_comp,D.geometric_cone]
  exact ((D.lift.map _).map τ).step_cone ((D.lift.map _).represents_map D.rigid.1 τ) h

theorem QuarticLift.descend (Q : QuarticLift I F m) (hQ : Q.rigid P) :
    ∃ (K : IntermediateField ℚ F) (_ : NumberField K) (D : ProjectiveMetricModel P K m),
      D.lift.map K.val.toRingHom = Q := by
  obtain ⟨s,hs⟩ := finiteConeEquations_exists P
  let K := Q.baseField ⊔ fieldOfCoords (equationCoords s)
  have : FiniteDimensional ℚ K := finiteDimensional_sup _ _
  have h : fieldOfCoords (equationCoords s) ≤ K := le_sup_right
  exact ⟨K,{},⟨Q.modelOver (K := K) le_sup_left,hQ,s,hs,equationOver h,equationOver_map h⟩,
    rfl⟩

theorem KummerPresentation.projectiveMetricModel [IsAlgClosed F]
    (H : KummerPresentation P) :
    ∃ (K : IntermediateField ℚ F) (_ : NumberField K) (m : ℕ),
      Nonempty (ProjectiveMetricModel P K m) := by
  obtain ⟨n,Q,hQ⟩ := H.rigid_lift
  obtain ⟨E,hE,D,_⟩ := Q.descend hQ
  exact ⟨E,hE,n,⟨D⟩⟩

end
end Bogomolov
