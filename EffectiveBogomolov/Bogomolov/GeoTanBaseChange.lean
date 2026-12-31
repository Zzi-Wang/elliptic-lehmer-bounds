import Bogomolov.GeoTanScalar

/-! Base change of polarized models and their subvarieties. The extended
subvariety is both the closure of the embedded points and the zero set
of the extended homogeneous ideal. Transversality is preserved. -/
namespace Bogomolov
open Filter MvPolynomial Set
open scoped Pointwise
noncomputable section
variable {A B I F L Y : Type*} [Field F] [Field L] {P : A → I → F} {Q : B → I → F}
    {S : Set A}

theorem geo_reparam_locus {p : A → B}
    (h : ∀ x, ∃ a : F, a ≠ 0 ∧ Q (p x) = a • P x) :
    locusIdeal Q (p '' S) = locusIdeal P S := by
  unfold locusIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨⟨n,hn⟩,he⟩
    refine ⟨⟨n,hn⟩,fun x => ?_⟩
    obtain ⟨a,ha,hx⟩ := h x.val
    have hz : eval (Q (p x.val)) f = 0 := he ⟨_,mem_image_of_mem p x.prop⟩
    rw [hx,hn.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ ha)] at hz
    exact hz
  · rintro ⟨⟨n,hn⟩,he⟩
    refine ⟨⟨n,hn⟩,?_⟩
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨a,_,h'⟩ := h x
    change eval (Q (p x)) f = 0
    rw [h',hn.eval_smul,he ⟨x,hx⟩,mul_zero]

theorem geo_reparam_continuous {p : A → B}
    (h : ∀ x, ∃ a : F, a ≠ 0 ∧ Q (p x) = a • P x) :
    @Continuous A B (zariski P) (zariski Q) p := by
  apply continuous_def.mpr
  intro s hs x hx
  obtain ⟨n,f,hf,hx',h'⟩ := hs (p x) hx
  refine ⟨n,f,hf,?_,fun y hy => h' (p y) ?_⟩
  · obtain ⟨a,_,he⟩ := h x
    rw [he,hf.eval_smul] at hx'
    exact right_ne_zero_of_mul hx'
  · obtain ⟨a,ha,he⟩ := h y
    rw [he,hf.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) hy

theorem geo_locus_closure (P : A → I → F) (S : Set A) :
    locusIdeal P (@closure A (zariski P) S) = locusIdeal P S := by
  let _ := zariski P
  refine le_antisymm (locus_antitone P subset_closure) ?_
  apply Ideal.span_le.mpr
  rintro f ⟨⟨n,hn⟩,he⟩
  refine Ideal.subset_span ⟨⟨n,hn⟩,fun x => ?_⟩
  by_contra hx
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp x.prop _ (basic_open P hn) hx
  exact hy (he ⟨y,hy'⟩)

variable {σ : F →+* L} {l : Ultrafilter Y} (E : GeoExtension σ l)
    [AddCommGroup A] (H : KummerPresentation P) [Finite I]

def GeoExtension.subvar (S : Set A) : Set (E.points H) :=
  @closure _ (zariski (E.coords H)) (E.embed H '' S)

theorem GeoExtension.locus (S : Set A) :
    locusIdeal (E.coords H) (E.subvar H S) =
      Ideal.map (MvPolynomial.map σ) (locusIdeal P S) := by
  let _ := σ.toAlgebra
  rw [GeoExtension.subvar,geo_locus_closure,geo_reparam_locus (E.coords_embed H)]
  exact geo_scalar_locus P S

theorem GeoExtension.continuous :
    @Continuous _ _ (zariski P) (zariski (E.coords H)) (E.embed H) := by
  let _ := σ.toAlgebra
  exact @Continuous.comp _ _ _ (zariski P) (zariski (fun x => σ ∘ P x))
    (zariski (E.coords H)) id (E.embed H) (geo_reparam_continuous (E.coords_embed H))
    (geo_scalar_continuous (L := L) P)

theorem GeoExtension.subvar_closed (S : Set A) :
    @IsClosed _ (zariski (E.coords H)) (E.subvar H S) := by
  let _ := zariski (E.coords H)
  exact isClosed_closure

theorem GeoExtension.subvar_iff {x : E.points H} :
    x ∈ E.subvar H S ↔ ∀ f ∈ equations (fun a : S => P a),
      eval (E.coords H x) (MvPolynomial.map σ f) = 0 := by
  constructor
  · intro hx f hf
    apply locus_eval _ _ hx
    rw [E.locus]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hf)
  · intro he
    by_contra hn
    obtain ⟨n,f,_,hf,hn'⟩ := separate_form _ (E.subvar_closed H S) hn
    rw [E.locus,locusIdeal,Ideal.map_span] at hf
    have hsub : Ideal.span (MvPolynomial.map σ '' equations (fun a : S => P a)) ≤
        RingHom.ker (eval (E.coords H x)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      exact he _ hg
    exact hn' (hsub hf)

theorem GeoExtension.subvar_preimage (hs : @IsClosed A (zariski P) S) :
    E.embed H ⁻¹' E.subvar H S = S := by
  let _ := zariski (E.coords H)
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨n,f,hf,hm,hn'⟩ := separate_form P hs hn
    have hv := (E.subvar_iff H).mp hx f ⟨⟨n,hf⟩,fun a => locus_eval P hm a.prop⟩
    have he := (E.form_value H (E.embed H x) hf).mp hv
    exact hn' (Germ.liftPred_const_iff.mp he)
  · exact fun hx => subset_closure (mem_image_of_mem (E.embed H) hx)

theorem GeoExtension.subvar_univ : E.subvar H univ = univ := by
  apply eq_univ_of_forall
  intro x
  apply (E.subvar_iff H).mpr
  intro f hf
  have h : f ∈ equations P := ⟨hf.1,fun y => hf.2 ⟨y,mem_univ _⟩⟩
  exact (E.form_zero H h).2 x

theorem GeoExtension.integral (hs : @IsIrreducible A (zariski P) S) :
    @IsIrreducible _ (zariski (E.coords H)) (E.subvar H S) := by
  let _ := zariski P
  let _ := zariski (E.coords H)
  exact (hs.image _ (E.continuous H).continuousOn).closure

theorem GeoExtension.proper (hs : IntegralProper P S) :
    IntegralProper (E.coords H) (E.subvar H S) := by
  refine ⟨E.subvar_closed H S,E.integral H hs.integral,?_⟩
  intro h
  apply hs.proper
  rw [← E.subvar_preimage H hs.closed,h,preimage_univ]

theorem GeoExtension.transverse (ht : transverse P S) :
    Bogomolov.transverse (E.coords H) (E.subvar H S) := by
  let _ := zariski P
  let _ := zariski (E.coords H)
  let U := AddSubgroup.closure (E.subvar H S - E.subvar H S)
  have he : AddSubgroup.closure (S-S) ≤ U.comap (E.embed H) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change E.embed H (a-b) ∈ U
    rw [map_sub]
    exact AddSubgroup.subset_closure (Set.mem_sub.mpr
      ⟨_,subset_closure (mem_image_of_mem (E.embed H) ha),
       _,subset_closure (mem_image_of_mem (E.embed H) hb),rfl⟩)
  have him : E.embed H '' (AddSubgroup.closure (S-S) : Set A) ⊆ (U : Set (E.points H)) :=
    image_subset_iff.mpr fun _ hx => he hx
  have hcl : E.embed H '' univ ⊆ closure (U : Set (E.points H)) := by
    rintro _ ⟨a,_,rfl⟩
    exact closure_mono him (image_closure_subset_closure_image (E.continuous H) ⟨a,ht a,rfl⟩)
  intro x
  exact closure_minimal hcl isClosed_closure
    (show x ∈ E.subvar H univ by rw [E.subvar_univ]; trivial)

def GeoExtension.polarized (D : PolarizedModel P) :
    PolarizedModel (E.coords D.toKummerPresentation) where
  toKummerPresentation := E.kummer _
  separates := E.separates D
  integral := by
    rw [← E.subvar_univ D.toKummerPresentation]
    exact E.integral _ D.integral

end
end Bogomolov
