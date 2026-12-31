import Bogomolov.MetricModelAdelic
import Bogomolov.GeoTanBaseChange
import Bogomolov.GeoTanTopology

/-! The descended metric on the geometric group. The analytic projective
locus of the number-field equations is homeomorphic to the extended group
of complex points. Its quartic self-map agrees with the group doubling at
every point, not only at the embedded algebraic points. -/

open Filter Topology MvPolynomial Projectivization
namespace Bogomolov
noncomputable section

variable {I A Y F L : Type*} [Field F] [Field L] [Fintype I] [AddCommGroup A]
    {P : A → I → F} {m : ℕ} {l : Ultrafilter Y} {σ : F →+* L}
    (E : GeoExtension σ l) (H : KummerPresentation P)

theorem GeoExtension.coords_metricCone (x : E.points H) :
    E.coords H x ∈ metricCone (fun a => σ ∘ P a) := by
  rw [metricCone_extension]
  exact ⟨E.coords_ne H x,fun _ hf => (E.form_zero H hf).2 x⟩

theorem GeoExtension.entire_cone :
    metricCone (fun a => σ ∘ P a) = metricCone (E.coords H) := by
  ext x
  rw [metricCone_extension]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨a,c,hc,rfl⟩ := E.representative H x hx he
    exact metricCone_scale (metricCone_mk (E.coords_ne H) a) hc
  · exact fun h => ⟨h.1,fun _ hf => h.2 _ (E.form_zero H hf)⟩

theorem QuarticLift.germ_step (Q : QuarticLift I F m) (h : Q.represents P)
    (x : GeoGerm l A) : ∃ c : GeoGerm l F, c ≠ 0 ∧
      (Q.map (geoConst (l : Filter Y))).step (geoPoint P x) = c • geoPoint P (2 • x) := by
  induction x using Germ.inductionOn with
  | _ x =>
    choose c hc he using fun z => h.2.2 (x z)
    refine ⟨Germ.ofFun c,(geo_germ_nonzero _).mpr (Eventually.of_forall hc),?_⟩
    rw [← Q.eval_forms_map]
    funext i
    have h' := geo_germ_eval (l := l) (fun z => P (x z)) (Q.forms i)
    refine h'.trans ?_
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => congrFun ((Q.eval_forms _).trans (he z)) i

theorem GeoExtension.quartic_represents (Q : QuarticLift I F m) (hQ : Q.represents P) :
    (Q.map σ).represents (E.coords H) := by
  refine ⟨E.coords_ne H,fun x => (Q.valid_cone_map hQ σ (E.coords_metricCone H x)).2 0,
    fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := E.coords_over H x
  obtain ⟨b,hb,hb'⟩ := E.coords_over H (2 • x)
  obtain ⟨c,hc,hc'⟩ := Q.germ_step hQ x.val
  have h : E.lift.comp σ = geoConst (l : Filter Y) := RingHom.ext E.eq_const
  refine geo_proportional E.lift (E.coords_ne H _)
    (div_ne_zero (mul_ne_zero (pow_ne_zero 4 ha) hc) hb) ?_
  rw [← QuarticLift.step_map,QuarticLift.map_comp,h,he,QuarticLift.step_scale,hc',hb',
    smul_smul,smul_smul,div_mul_cancel₀ _ hb]
  rfl

variable [CharZero F] {K : IntermediateField ℚ F} (D : ProjectiveMetricModel P K m)

theorem GeoExtension.model_doubling (τ : K →+* L)
    (hτ : σ.comp K.val.toRingHom = τ) :
    (D.lift.map τ).represents (E.coords H) := by
  rw [← hτ,← QuarticLift.map_comp]
  exact E.quartic_represents H _ D.rigid.1

variable {τ : F →+* ℂ} (G : GeoExtension τ l) (U : PolarizedModel P)

theorem GeoExtension.model_range (v : K →+* ℂ) (hv : τ.comp K.val.toRingHom = v) :
    Set.range (geoClass (G.kummer H)) = D.variety v := by
  subst v
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    rw [geoClass,D.mk_mem,D.geometric_cone]
    exact G.coords_metricCone H x
  · intro hp
    change p.rep ∈ D.cone _ at hp
    rw [D.geometric_cone,metricCone_extension] at hp
    obtain ⟨x,c,hc,he⟩ := G.representative H p.rep hp.1 hp.2
    exact ⟨x,((mk_rep p).symm.trans ((Projectivization.mk_eq_mk_iff' ..).mpr
      ⟨c,he.symm⟩)).symm⟩

def GeoExtension.metricHomeomorph (v : K →+* ℂ) (hv : τ.comp K.val.toRingHom = v) :
    let _ := geoTopology (G.kummer U.toKummerPresentation)
    (G.points U.toKummerPresentation) ≃ₜ (D.variety v) := by
  let _ := geoTopology (G.kummer U.toKummerPresentation)
  have h : IsEmbedding (geoClass (G.kummer U.toKummerPresentation)) :=
    ⟨IsInducing.induced _,geoClass_injective (G.polarized U)⟩
  exact h.toHomeomorph.trans
    (Homeomorph.setCongr (G.model_range U.toKummerPresentation D v hv))

end
end Bogomolov
