import Bogomolov.GeoTanPairDomain

/-! Solving the generic incidence problem in a domain, first for one
point and then for two. In each case the specialization is allowed
to have an arbitrary nontrivial commutative ring as target. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
universe u v
variable {ι : Type u} {F : Type v} [Field F] [Fintype ι]
    {p : GeoHyperRing ι F} {K : Type*} [Field K]
    [Algebra (GeoHyperRing ι F) K] [IsFractionRing (GeoHyperRing ι F) K]
    {R B : Type*} [CommRing R] [CommRing B]

omit [Fintype ι] in
theorem geo_generic_coefficients {a : K →+* R} {r : B →+* R}
    (hr : ∀ x, IsUnit (r x) → IsUnit x) {j : F →+* B} {c : Option ι → B}
    (hj : r.comp j = (a.comp (algebraMap (GeoHyperRing ι F) K)).comp C)
    (hc : r ∘ c = (a.comp (algebraMap (GeoHyperRing ι F) K)) ∘ X) :
    ∃ b : K →+* B, r.comp b = a ∧
      (b.comp (algebraMap (GeoHyperRing ι F) K)).comp C = j ∧
      (b.comp (algebraMap (GeoHyperRing ι F) K)) ∘ X = c := by
  have he : r.comp (eval₂Hom j c) = a.comp (algebraMap (GeoHyperRing ι F) K) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact DFunLike.congr_fun hj y
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X']
      exact congrFun hc i
  obtain ⟨b,hb,hb'⟩ := geo_cover_fractions hr he
  exact ⟨b,hb,by rw [hb']; exact RingHom.ext (fun _ => eval₂Hom_C _ _ _),
    by rw [hb']; exact funext fun _ => eval₂Hom_X' _ _ _⟩

omit [IsFractionRing (GeoHyperRing ι F) K] in
theorem geo_generic_eval (a : K →+* R) (x : ι → R) :
    eval₂Hom a x (geoGenericSection p K) =
      eval₂Hom ((a.comp (algebraMap (GeoHyperRing ι F) K)).comp C)
        (geoHyperPoint ((a.comp (algebraMap (GeoHyperRing ι F) K)) ∘ X) x) p :=
  geoHyperSection_eval _ _ _ _ _

variable [Nontrivial R]

theorem geo_generic_lift (hp : Irreducible p) (a : K →+* R) (x : ι → R)
    (hx : eval₂Hom a x (geoGenericSection p K) = 0) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : IsDomain B)
      (r : B →+* R) (b : K →+* B) (y : ι → B),
      r.comp b = a ∧ r ∘ y = x ∧ eval₂Hom b y (geoGenericSection p K) = 0 := by
  let t := a.comp (algebraMap (GeoHyperRing ι F) K)
  let c := t ∘ X
  have _ := geoRoot_domain hp
  rw [geo_generic_eval] at hx
  obtain ⟨s,hj,hp'⟩ := geoRoot_specialize (t.comp C) (geoHyperPoint c x) hx
  obtain ⟨B,hB,hD,r,j,w,hr,he,hw⟩ := geo_free_lifts s (c ∘ some)
  let z := j ∘ geoRoot p
  have hz : r ∘ z = geoHyperPoint c x :=
    (congrArg (fun f : GeoHypersurface p →+* R => f ∘ geoRoot p) he).trans hp'
  have hc := geoSlopeSection_map r hz hw
  have hd : r.comp (j.comp (algebraMap F _)) = t.comp C := by rw [← RingHom.comp_assoc,he,hj]
  obtain ⟨b,hb,hb',hb''⟩ := geo_generic_coefficients (a := a) hr hd hc
  refine ⟨B,hB,hD,r,b,z ∘ some,hb,funext (fun i => congrFun hz (some i)),?_⟩
  rw [geo_generic_eval,hb',hb'',geoSlopeSection_first]
  exact geoRoot_map (geoRoot_spec p) j

theorem geo_generic_lift_pair [IsAlgClosed F] (hp : Irreducible p)
    (a : K →+* R) (x y : ι → R)
    (hx : eval₂Hom a x (geoGenericSection p K) = 0)
    (hy : eval₂Hom a y (geoGenericSection p K) = 0)
    {i : ι} (hi : IsUnit (x i-y i)) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : IsDomain B)
      (r : B →+* R) (b : K →+* B) (u v : ι → B),
      (∀ z, IsUnit (r z) → IsUnit z) ∧ r.comp b = a ∧ r ∘ u = x ∧ r ∘ v = y ∧
      eval₂Hom b u (geoGenericSection p K) = 0 ∧ eval₂Hom b v (geoGenericSection p K) = 0 := by
  let t := a.comp (algebraMap (GeoHyperRing ι F) K)
  let c := t ∘ X
  rw [geo_generic_eval] at hx hy
  obtain ⟨A,hA,hd,s,f,U,V,hs,hU,hV,hU',hV'⟩ :=
    geo_point_pair_domain hp (t.comp C) (geoHyperPoint c x) (geoHyperPoint c y) hx hy
  obtain ⟨B,hB,hD,r,j,w,hr,he,hw⟩ := geo_free_lifts s (c ∘ some)
  have hu : r ∘ j ∘ U = geoHyperPoint c x :=
    (congrArg (fun f : A →+* R => f ∘ U) he).trans hU
  have hv : r ∘ j ∘ V = geoHyperPoint c y :=
    (congrArg (fun f : A →+* R => f ∘ V) he).trans hV
  obtain ⟨a',ha',ha₁,ha₂⟩ := geo_incidence_correct r hr hu hv hw hi
  have h : r.comp (j.comp f) = t.comp C := by rw [← RingHom.comp_assoc,he,hs]
  obtain ⟨b,hb,hb',hb''⟩ := geo_generic_coefficients (a := a) hr h ha'
  refine ⟨B,hB,hD,r,b,(j ∘ U) ∘ some,(j ∘ V) ∘ some,hr,hb,funext (fun i => congrFun hu (some i)),
    funext (fun i => congrFun hv (some i)),?_,?_⟩
  · rw [geo_generic_eval,hb',hb'',ha₁]
    exact geoRoot_map hU' j
  · rw [geo_generic_eval,hb',hb'',ha₂]
    exact geoRoot_map hV' j

end
end Bogomolov