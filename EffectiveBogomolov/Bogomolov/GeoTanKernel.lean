import Bogomolov.GeoTanLinear

/-! Quotient by the radial direction. Translation has no infinitesimal
kernel on the projective tangent space, because translation back is
represented by another homogeneous chart. -/
namespace Bogomolov
open Set Module TrivSqZeroExt MvPolynomial
noncomputable section
variable {I A F : Type*} [Field F]

theorem normJet_radial {v : I → DualNumber F} {i : I}
    (hi : (v i).fst ≠ 0) (h : normJet i v = 0) :
    ∃ c : F, ∀ j, (v j).snd = c * (v j).fst := by
  refine ⟨(v i).snd * (v i).fst⁻¹,fun j => ?_⟩
  have he : ((v i)⁻¹ * v j).snd = 0 := congrFun h j
  have hm : v i * ((v i)⁻¹ * v j) = v j := by
    rw [← mul_assoc,TrivSqZeroExt.mul_inv_cancel hi,one_mul]
  conv_lhs => rw [← hm]
  rw [DualNumber.snd_mul,he,mul_zero,zero_add,fst_mul,fst_inv,mul_assoc]

def geoInfUnit (a : F) : DualNumber F := ⟨1,a⟩

theorem geoJet_radial (x : I → F) (c : F) :
    geoJet x (c • x) = (geoInfUnit c) • (fun i => inl (x i) : I → DualNumber F) := by
  funext i
  apply TrivSqZeroExt.ext
  · exact (one_mul _).symm
  · change c * x i = 1 * 0 + c * x i
    simp

theorem normJet_const (x : I → F) (i : I) :
    normJet i (fun j => inl (x j) : I → DualNumber F) = 0 := by
  funext j
  simp only [normJet,DualNumber.snd_mul,snd_inv,snd_inl,smul_zero,neg_zero,zero_mul,
    mul_zero,add_zero,Pi.zero_apply]

variable {P : A → I → F} {f : A → A}

theorem GeoMap.jet_fixed (m : GeoMap P f) (x : I → F) :
    m.jet (fun j => inl (x j)) = fun j => inl (eval x (m.pol j)) := by
  funext j
  have he := comp_aeval_apply x (Algebra.ofId F (DualNumber F)) (m.pol j)
  simp only [aeval_eq_eval,Algebra.ofId_apply,TrivSqZeroExt.algebraMap_eq_inl] at he
  exact he.symm

theorem GeoMap.normJet_zero (m : GeoMap P f) {v : I → DualNumber F} {i j : I}
    (hi : (v i).fst ≠ 0) (hz : normJet i v = 0)
    (hj : (m.jet v j).fst ≠ 0) :
    normJet j (m.jet v) = 0 := by
  obtain ⟨c,hc⟩ := normJet_radial hi hz
  let x := fun i => (v i).fst
  have he : v = geoJet x (c • x) := funext fun k => TrivSqZeroExt.ext rfl (hc k)
  have hm : m.jet v = (geoInfUnit c)^m.deg •
      (fun k => inl (eval x (m.pol k)) : I → DualNumber F) := by
    rw [he,geoJet_radial,m.jet_smul,m.jet_fixed]
  rw [hm] at hj ⊢
  change (((geoInfUnit c)^m.deg) * inl (eval x (m.pol j))).fst ≠ 0 at hj
  rw [fst_mul] at hj
  rw [normJet_smul (i := j) (v := fun k => inl (eval x (m.pol k))) (right_ne_zero_of_mul hj) (left_ne_zero_of_mul hj),normJet_const]

variable [AddCommGroup A] (H : KummerPresentation P) {x : A}

theorem geo_velocity_zero {v : I → DualNumber F} (hv : ConeJet P univ x v)
    (h : velocity H x v = 0) : normJet (H.entry x) v = 0 := by
  let m := (GeoMap.ident P).back H x
  let j := H.entry ((x + -x) - x)
  let n := (GeoMap.ident P).add H (GeoMap.const P x) j
  have hm : m.Live x := (GeoMap.ident_live P x).back H
  have hh := hm.add H (GeoMap.const_live P x x) (H.entry_ne ((x + -x) - x))
  have hne : P ((id x + -id x)+x) (H.entry x) ≠ 0 := by simpa using H.entry_ne x
  have he := GeoMap.normalized_agree hh (GeoMap.ident_live P x) hv (mem_univ _)
    (by intro a _; simp) hne
  rw [GeoMap.jet_ident] at he
  have hn : (m.add H (GeoMap.const P x) j).jet v = n.jet (m.jet v) := by
    unfold n
    rw [GeoMap.jet_add,GeoMap.jet_add,GeoMap.jet_ident,GeoMap.jet_const,GeoMap.jet_const]
  rw [← he,hn]
  refine n.normJet_zero (hm.ne hv (i := H.entry 0) (by simpa using H.entry_ne 0)) h ?_
  rw [← hn]
  exact hh.ne hv hne

theorem geoInvariant_radial (x : A) (a : F) :
    geoInvariant H x (a • P x) = 0 := by
  change velocity H x (geoJet (P x) (a • P x)) = _
  rw [geoJet_radial,velocity_smul H (coneJet_const (mem_univ x) P)
    (show (geoInfUnit a).fst ≠ 0 from one_ne_zero),velocity_const]

theorem geoInvariant_ker {S : Set A} (hx : x ∈ S) :
    geoAffineTangent (locusIdeal P S) (P x) ⊓ LinearMap.ker (geoInvariant H x) =
      Submodule.span F {P x} := by
  ext v
  rw [Submodule.mem_inf,Submodule.mem_span_singleton,LinearMap.mem_ker]
  constructor
  · rintro ⟨hv,h⟩
    have hz := geo_velocity_zero H ((geoAffineTangent_jet hx).mp hv).ambient h
    obtain ⟨a,ha⟩ := normJet_radial (v := geoJet (P x) v) (i := H.entry x) (H.entry_ne x) hz
    exact ⟨a,funext fun i => (ha i).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨Submodule.smul_mem _ _ (geoAffineTangent_radial hx),geoInvariant_radial H _ _⟩

theorem geoTangent_rank [Finite I] {S : Set A} (hx : x ∈ S) :
    finrank F (geoTangent H S x) + 1 =
      finrank F (geoAffineTangent (locusIdeal P S) (P x)) := by
  let V := geoAffineTangent (locusIdeal P S) (P x)
  let T := geoInvariant H x
  have hr := (T.comp V.subtype).finrank_range_add_finrank_ker
  have hk : (LinearMap.ker (T.comp V.subtype)).map V.subtype = Submodule.span F {P x} := by
    rw [LinearMap.ker_comp,Submodule.map_comap_subtype]
    exact geoInvariant_ker H hx
  have hn := Submodule.finrank_map_subtype_eq V (LinearMap.ker (T.comp V.subtype))
  rw [hk,finrank_span_singleton (H.nonzero x)] at hn
  rw [LinearMap.range_comp,Submodule.range_subtype,← hn] at hr
  exact hr

end
end Bogomolov
