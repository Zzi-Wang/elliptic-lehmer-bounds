import Bogomolov.GeoTanTranslation

/-! The graph of the translated Zariski tangent spaces is closed in
the product of the analytic topology and the fixed real Lie space.
No continuity of a representative of a projective point is assumed. -/
namespace Bogomolov
open Set Module MvPolynomial TrivSqZeroExt Projectivization
noncomputable section
variable {X I A E : Type*} [TopologicalSpace X]

def GeoDualContinuous (v : X → DualNumber ℂ) : Prop :=
  Continuous (fun x => (v x).fst) ∧ Continuous (fun x => (v x).snd)

theorem GeoDualContinuous.mul {v w : X → DualNumber ℂ}
    (hv : GeoDualContinuous v) (hw : GeoDualContinuous w) :
    GeoDualContinuous (fun x => v x * w x) := by
  simp only [GeoDualContinuous,fst_mul,DualNumber.snd_mul]
  exact ⟨hv.1.mul hw.1,(hv.1.mul hw.2).add (hv.2.mul hw.1)⟩

theorem geoDualContinuous_eval {v : X → I → DualNumber ℂ}
    (hv : ∀ i, GeoDualContinuous fun x => v x i) (f : MvPolynomial I ℂ) :
    GeoDualContinuous (fun x => aeval (v x) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact ⟨continuous_const,continuous_const⟩
  | add p q hp hq =>
    simp only [GeoDualContinuous,map_add,fst_add,snd_add]
    exact ⟨hp.1.add hq.1,hp.2.add hq.2⟩
  | mul_X f i ih =>
    simp only [map_mul,aeval_X]
    exact ih.mul (hv i)

theorem GeoDualContinuous.zeroSet {v : X → DualNumber ℂ} (hv : GeoDualContinuous v) :
    IsClosed {x | v x = 0} := by
  have he : {x | v x = 0} = {x | (v x).fst = 0} ∩ {x | (v x).snd = 0} := by
    ext x
    exact ⟨fun h => by change v x = 0 at h; simp [h],fun h => TrivSqZeroExt.ext h.1 h.2⟩
  rw [he]
  exact (isClosed_eq hv.1 continuous_const).inter (isClosed_eq hv.2 continuous_const)

variable [AddCommGroup A] {P : A → I → ℂ} (H : KummerPresentation P)

def geoForwardEquation (j : I) (g : MvPolynomial I ℂ) (u p : I → ℂ) :=
  aeval (dualAdd H j (geoOriginJet H u) (fun i => inl (p i))) g

theorem geoForwardEquation_scale (j : I) {g : MvPolynomial I ℂ} {d : ℕ}
    (hg : g.IsHomogeneous d) (u p : I → ℂ) (a : ℂ) :
    geoForwardEquation H j g u (a • p) =
      ((inl a : DualNumber ℂ)^2)^d * geoForwardEquation H j g u p := by
  have he : dualAdd H j (geoOriginJet H u) (fun i => inl ((a • p) i)) =
      (inl a : DualNumber ℂ)^2 • dualAdd H j (geoOriginJet H u) (fun i => inl (p i)) := by
    funext i
    have hp : (fun k : I × I => geoOriginJet H u k.1 * inl ((a • p) k.2)) =
        (inl a : DualNumber ℂ) • (fun k => geoOriginJet H u k.1 * inl (p k.2)) := by
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,inl_mul]
      ring
    rw [dualAdd,hp,jet_homogeneous_smul (H.quadratic _)]
    rfl
  rw [geoForwardEquation,he,jet_homogeneous_smul hg]
  rfl

theorem geoForwardEquation_rep (j : I) {g : MvPolynomial I ℂ} {d : ℕ}
    (hg : g.IsHomogeneous d) (u p : I → ℂ) (hp : p ≠ 0) :
    geoForwardEquation H j g u (Projectivization.mk ℂ p hp).rep = 0 ↔
      geoForwardEquation H j g u p = 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ p hp
  rw [← ha,Units.smul_def,geoForwardEquation_scale H j hg]
  let b : DualNumber ℂ := ((inl (a : ℂ) : DualNumber ℂ)^2)^d
  have hb : b.fst ≠ 0 := by
    unfold b
    rw [fst_pow,fst_pow,fst_inl]
    exact pow_ne_zero _ (pow_ne_zero _ a.ne_zero)
  constructor
  · intro h
    have hz := congrArg (b⁻¹ * ·) h
    change b⁻¹ * (b * geoForwardEquation H j g u p) = _ at hz
    rwa [← mul_assoc,TrivSqZeroExt.inv_mul_cancel hb,one_mul,mul_zero] at hz
  · intro h
    rw [h,mul_zero]

theorem geoForwardEquation_continuous (j : I) (g : MvPolynomial I ℂ)
    {p u : X → I → ℂ} (hp : Continuous p) (hu : Continuous u) :
    GeoDualContinuous (fun x => geoForwardEquation H j g (u x) (p x)) := by
  apply geoDualContinuous_eval
  intro i
  apply geoDualContinuous_eval
  intro k
  apply GeoDualContinuous.mul
  · refine ⟨continuous_const,?_⟩
    exact continuous_const.mul ((continuous_apply k.1).comp hu)
  · exact ⟨(continuous_apply k.2).comp hp,continuous_const⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H ≃ₗ[ℝ] E)

theorem geoForwardEquation_closed (j : I) {g : MvPolynomial I ℂ} {d : ℕ}
    (hg : g.IsHomogeneous d) :
    IsClosed {z : Projectivization ℂ (I → ℂ) × E |
      geoForwardEquation H j g (e.symm z.2).val z.1.rep = 0} := by
  let Y := {x : I → ℂ // x ≠ 0}
  let q : Y × E → Projectivization ℂ (I → ℂ) × E := Prod.map (mk' ℂ) id
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_mk'.prodMap IsOpenQuotientMap.id
  rw [← hq.isQuotientMap.isCoinducing.isClosed_preimage]
  have he : q ⁻¹' {z | geoForwardEquation H j g (e.symm z.2).val z.1.rep = 0} =
      {z : Y × E | geoForwardEquation H j g (e.symm z.2).val z.1.val = 0} :=
    Set.ext fun z => geoForwardEquation_rep H j hg _ _ z.1.prop
  rw [he]
  have hu : Continuous (fun z : Y × E => (e.symm z.2).val) :=
    continuous_subtypeVal.comp (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_snd)
  exact (geoForwardEquation_continuous H j g (continuous_subtypeVal.comp continuous_fst)
    hu).zeroSet

theorem geoPlane_graph {p : X → A} (hp : @Continuous _ _ _ (geoTopology H) p)
    {S : Set A} (hm : ∀ x, p x ∈ S) :
    IsClosed {z : X × E | z.2 ∈ geoPlane H e S (p z.1)} := by
  let _ := geoTopology H
  have hc : Continuous (geoClass H ∘ p) :=
    (show Continuous (geoClass H) from continuous_induced_dom).comp hp
  have he : {z : X × E | z.2 ∈ geoPlane H e S (p z.1)} =
      ⋂ j, ⋂ g : equations (fun a : S => P a),
        {z : X × E | geoForwardEquation H j g.val (e.symm z.2).val (P (p z.1)) = 0} := by
    ext z
    rw [mem_ofPred_eq,geoPlane_iff,geoForward_iff H (e.symm z.2).prop (hm _)]
    simp only [mem_iInter,mem_ofPred_eq,Subtype.forall,geoForwardEquation]
  rw [he]
  refine isClosed_iInter fun j => isClosed_iInter fun g => ?_
  obtain ⟨d,hd⟩ := g.prop.1
  have hf := (geoForwardEquation_closed H e j hd).preimage
    (hc.prodMap (continuous_id (X := E)))
  convert hf using 1
  exact Set.ext fun z => (geoForwardEquation_rep H j hd _ _ (H.nonzero (p z.1))).symm

end
end Bogomolov
