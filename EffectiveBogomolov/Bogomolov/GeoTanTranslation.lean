import Bogomolov.GeoTanMean

/-! Equations for membership in the translated tangent plane.
A vector in the fixed Lie chart is transported to a variable point by
the quadratic addition law. All coordinate rows, including rows where
the homogeneous representative vanishes, satisfy the same equations. -/
namespace Bogomolov
open Set Module TrivSqZeroExt MvPolynomial
noncomputable section
variable {I A F : Type*} [Field F] {P : A → I → F} {x : A} {S T : Set A}
    {f : A → A} {p : I → DualNumber F}

theorem GeoMap.jet_locus (m : GeoMap P f) (hp : ConeJet P S x p)
    (h : MapsTo f S T) {g : MvPolynomial I F} (hg : g ∈ equations (fun y : T => P y)) :
    aeval (m.jet p) g = 0 := by
  obtain ⟨⟨d,hd⟩,he⟩ := hg
  have hz (y : S) : eval (P y) (aeval m.pol g) = 0 := by
    obtain ⟨c,hc⟩ := m.represents y
    rw [eval_substitute,hc,hd.eval_smul,he ⟨f y,h y.prop⟩,mul_zero]
  have hq := hp.2 (aeval m.pol g) (Ideal.subset_span ⟨⟨_,hd.aeval m.pol m.hom⟩,hz⟩)
  rw [comp_aeval_apply] at hq
  exact hq

theorem normJet_rescale {v : I → DualNumber F} {q : I → F} {a : F}
    (ha : a ≠ 0) (h : ∀ j, (v j).fst = a * q j) {i : I} (hi : q i ≠ 0) :
    ∃ c : DualNumber F, c.fst ≠ 0 ∧ geoJet q (q i • normJet i v) = c • v := by
  let c : DualNumber F := inl (q i) * (v i)⁻¹
  have hc : c.fst ≠ 0 := by
    change (inl (q i) * (v i)⁻¹ : DualNumber F).fst ≠ 0
    rw [fst_mul,fst_inl,fst_inv,h]
    exact mul_ne_zero hi (inv_ne_zero (mul_ne_zero ha hi))
  refine ⟨c,hc,?_⟩
  funext j
  change geoJet q (q i • normJet i v) j = c * v j
  unfold c
  rw [mul_assoc]
  apply TrivSqZeroExt.ext
  · rw [fst_mul,fst_mul,fst_inl,fst_inv,h,h]
    change q j = _
    field_simp
  · rw [DualNumber.snd_mul,fst_inl,snd_inl,zero_mul,add_zero]
    rfl

variable [AddCommGroup A] (H : KummerPresentation P)

def geoOriginJet (u : I → F) := geoJet (P 0) (P 0 (H.entry 0) • u)

def geoForward (x : A) (j : I) : GeoMap P (fun y => y+x) :=
  (GeoMap.ident P).add H (GeoMap.const P x) j

theorem geoForward_jet (x : A) (j : I) (p : I → DualNumber F) :
    (geoForward H x j).jet p = dualAdd H j p (fun i => inl (P x i)) := by
  rw [geoForward,GeoMap.jet_add,GeoMap.jet_ident,GeoMap.jet_const]

theorem geoOriginJet_mem {u : I → F} (hu : u ∈ geoLie H) :
    ConeJet P univ 0 (geoOriginJet H u) ∧ velocity H 0 (geoOriginJet H u) = u := by
  obtain ⟨v,hv,rfl⟩ := (geoLie_iff _).mp hu
  obtain ⟨c,hc,he⟩ := normJet_rescale (v := v) (q := P 0) (a := 1) one_ne_zero
    (fun j => by rw [hv.1,one_mul]) (H.entry_ne 0)
  refine ⟨⟨fun _ => rfl,?_⟩,?_⟩
  · unfold geoOriginJet
    rw [he]
    exact hv.smul_zero c
  · rw [geoOriginJet,he,velocity_smul H hv hc,velocity_origin H hv]

theorem geoForward_vanish (hp : ConeJet P S x p) (j : I)
    {g : MvPolynomial I F} (hg : g ∈ equations (fun y : S => P y)) :
    aeval ((geoForward H x j).jet (geoOriginJet H (velocity H x p))) g = 0 := by
  let m := (GeoMap.ident P).back H x
  have hm : m.Live x := (GeoMap.ident_live P x).back H
  obtain ⟨a,ha,he⟩ := hm
  have hv (i : I) : (m.jet p i).fst = a * P 0 i := by
    rw [m.jet_fst hp]
    have hx : eval (P x) (m.pol i) = a * P (id x + -id x) i := congrFun he i
    simpa using hx
  obtain ⟨c,_,hc⟩ := normJet_rescale ha hv (H.entry_ne 0)
  have he' : geoOriginJet H (velocity H x p) = c • m.jet p := hc
  have hz : (geoForward H x j).jet (m.jet p) = (m.add H (GeoMap.const P x) j).jet p := by
    rw [geoForward_jet,GeoMap.jet_add,GeoMap.jet_const]
  rw [he',GeoMap.jet_smul,jet_homogeneous_smul (Classical.choose_spec hg.1),hz]
  rw [GeoMap.jet_locus _ hp (by intro y hy; simpa using hy) hg,mul_zero]

theorem geoForward_iff {u : I → F} (hu : u ∈ geoLie H) (hmemb : x ∈ S) :
    u ∈ geoTangent H S x ↔
    ∀ j, ∀ g ∈ equations (fun y : S => P y),
      aeval (dualAdd H j (geoOriginJet H u) (fun i => inl (P x i))) g = 0 := by
  have hx : x ∈ S → (u ∈ geoTangent H S x ↔ ∃ v, ConeJet P S x v ∧ velocity H x v = u) :=
    fun h => geoTangent_iff H h
  constructor
  · intro h j g hg
    obtain ⟨v,hv,hv'⟩ := (hx hmemb).mp h
    rw [← hv',← geoForward_jet]
    exact geoForward_vanish H hv j hg
  · intro h
    let j := H.entry (0-x)
    have hm : (geoForward H x j).Live 0 :=
      (GeoMap.ident_live P 0).add H (GeoMap.const_live P x 0) (H.entry_ne _)
    obtain ⟨hv,he⟩ := geoOriginJet_mem H hu
    obtain ⟨w,c,hw,hc,hc'⟩ := hm.rescale hv
    have he' := velocity_translated H hm hv (by intro y; abel)
    rw [hc',velocity_smul H hw hc,he] at he'
    have hzero : ∀ g ∈ locusIdeal P S, aeval w g = 0 := by
      suffices locusIdeal P S ≤ RingHom.ker (aeval w).toRingHom from fun _ hg => this hg
      apply Ideal.span_le.mpr
      intro g hg
      have hz := h j g hg
      rw [← geoForward_jet,hc',jet_homogeneous_smul (Classical.choose_spec hg.1)] at hz
      change aeval w g = 0
      have hpow : (c^(Classical.choose hg.1)).fst ≠ 0 := by rw [fst_pow]; exact pow_ne_zero _ hc
      exact (show _ = _ from calc
        aeval w g = (c^(Classical.choose hg.1))⁻¹ * (c^(Classical.choose hg.1) * aeval w g) := by
          rw [← mul_assoc,TrivSqZeroExt.inv_mul_cancel hpow,one_mul]
        _ = 0 := by rw [hz,mul_zero])
    rw [zero_add] at hw he'
    exact (hx hmemb).mpr ⟨w,⟨hw.1,hzero⟩,he'⟩

end
end Bogomolov
