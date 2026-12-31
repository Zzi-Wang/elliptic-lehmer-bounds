import Bogomolov.GeoTanParameter

/-! Continuous projective representatives on a pivot chart.
These are defined on all points and used near their pivot centre. -/
namespace Bogomolov
open Set Filter MvPolynomial Module Projectivization Topology
noncomputable section
variable {I A Y : Type*}

def geoScale (i : I) (a : ℂ) (p : I → ℂ) := (a / p i) • p

theorem geoScale_smul (i : I) (a : ℂ) (p : I → ℂ) {c : ℂ} (hc : c ≠ 0) :
    geoScale i a (c • p) = geoScale i a p := by
  unfold geoScale
  rw [Pi.smul_apply,smul_eq_mul,smul_smul]
  congr 1
  rw [mul_comm c,div_mul_eq_div_div,div_mul_cancel₀ _ hc]

theorem geoScale_pivot (i : I) (a : ℂ) {p : I → ℂ} (hp : p i ≠ 0) :
    geoScale i a p i = a := div_mul_cancel₀ _ hp

theorem geoScale_self (i : I) {p : I → ℂ} (hp : p i ≠ 0) :
    geoScale i (p i) p = p := by rw [geoScale,div_self hp,one_smul]

theorem geoScale_rep (i : I) (a : ℂ) {p : I → ℂ} (hp : p ≠ 0) :
    geoScale i a (Projectivization.mk ℂ p hp).rep = geoScale i a p := by
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep ℂ p hp
  rw [← hc,Units.smul_def,geoScale_smul _ _ _ c.ne_zero]

theorem geoScale_continuousAt (i : I) (a : ℂ) {p : I → ℂ} (hp : p i ≠ 0) :
    ContinuousAt (geoScale i a) p :=
  (continuousAt_const.div (continuous_apply i).continuousAt hp).smul continuousAt_id

theorem geoScale_rep_continuousAt (i : I) (a : ℂ) {p : I → ℂ} (hp : p ≠ 0)
    (hi : p i ≠ 0) :
    ContinuousAt (fun z : Projectivization ℂ (I → ℂ) => geoScale i a z.rep)
      (Projectivization.mk ℂ p hp) := by
  let q : {x : I → ℂ // x ≠ 0} := ⟨p,hp⟩
  let g := fun z : Projectivization ℂ (I → ℂ) => geoScale i a z.rep
  change ContinuousAt g (mk' ℂ q)
  rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff]
  have he : g ∘ mk' ℂ = fun x => geoScale i a x.val := funext fun x => geoScale_rep _ _ x.prop
  rw [he]
  exact (geoScale_continuousAt i a hi).comp (f := Subtype.val) (x := q)
    continuous_subtypeVal.continuousAt

variable [AddCommGroup A] {P : A → I → ℂ} (H : KummerPresentation P)

def geoRep (x y : A) := geoScale (H.entry x) (P x (H.entry x)) (P y)

theorem geoRep_self (x : A) : geoRep H x x = P x := geoScale_self _ (H.entry_ne _)

theorem geoRep_continuousAt (x : A) :
    @ContinuousAt _ _ (geoTopology H) _ (geoRep H x) x := by
  let _ := geoTopology H
  have he : geoRep H x = (fun z : Projectivization ℂ (I → ℂ) =>
      geoScale (H.entry x) (P x (H.entry x)) z.rep) ∘ geoClass H :=
    funext fun y => (geoScale_rep _ _ (H.nonzero y)).symm
  rw [he]
  exact (geoScale_rep_continuousAt _ _ (H.nonzero x) (H.entry_ne x)).comp
    (f := geoClass H) (x := x)
    (show Continuous (geoClass H) from continuous_induced_dom).continuousAt

theorem geoRep_eventually (x : A) :
    ∀ᶠ y in @nhds _ (geoTopology H) x, P y (H.entry x) ≠ 0 ∧
      geoRep H x y (H.entry x) = P x (H.entry x) ∧
      ∃ c : ℂ, c ≠ 0 ∧ geoRep H x y = c • P y := by
  let _ := geoTopology H
  have ho : IsOpen {y | P y (H.entry x) ≠ 0} := by
    simpa only [eval_X] using geo_basic_open H (isHomogeneous_X ℂ (H.entry x))
  filter_upwards [ho.mem_nhds (H.entry_ne x)] with y hy
  exact ⟨hy,geoScale_pivot _ _ hy,_,div_ne_zero (H.entry_ne x) hy,rfl⟩

theorem geo_tendsto {l : Filter Y} {f : Y → A} {x : A} {p : Y → I → ℂ}
    (hp : Tendsto p l (𝓝 (P x)))
    (he : ∀ᶠ y in l, ∃ c : ℂ, c ≠ 0 ∧ p y = c • P (f y)) :
    Tendsto f l (@nhds _ (geoTopology H) x) := by
  classical
  let _ := geoTopology H
  let q : Y → {v : I → ℂ // v ≠ 0} :=
    fun y => if h : p y ≠ 0 then ⟨p y,h⟩ else ⟨P x,H.nonzero x⟩
  have hn : ∀ᶠ y in l, p y ≠ 0 := hp.eventually (isOpen_ne.mem_nhds (H.nonzero x))
  have hq : Tendsto q l (𝓝 ⟨P x,H.nonzero x⟩) := by
    apply tendsto_subtype_rng.mpr
    exact hp.congr' (hn.mono fun y hy => by simp only [q,dite_eq_left hy])
  rw [(IsInducing.induced (geoClass H)).tendsto_nhds_iff]
  refine ((continuous_mk' (K := ℂ)).continuousAt.tendsto.comp hq).congr' ?_
  filter_upwards [he,hn] with y hy hn'
  obtain ⟨c,hc,he'⟩ := hy
  apply (Projectivization.mk_eq_mk_iff ℂ (q y).val (P (f y)) (q y).prop (H.nonzero _)).mpr
  refine ⟨Units.mk0 c hc,?_⟩
  simpa only [q,dite_eq_left hn',Units.smul_def,Units.val_mk0] using he'.symm

end
end Bogomolov
