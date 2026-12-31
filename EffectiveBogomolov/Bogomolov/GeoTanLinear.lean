import Bogomolov.GeoTanBaseDegree

/-! The translated Zariski tangent space as an actual linear subspace
of a fixed projective chart. -/
namespace Bogomolov
open Set Module TrivSqZeroExt MvPolynomial
noncomputable section
variable {I A F : Type*} [Field F]

def geoJet (x v : I → F) : I → DualNumber F := fun i => ⟨x i,v i⟩

def geoDilate (a : F) : DualNumber F →ₐ[F] DualNumber F :=
  TrivSqZeroExt.map (a • LinearMap.id)

theorem geoDilate_fst (a : F) (x : DualNumber F) :
    (geoDilate a x).fst = x.fst := fst_map _ _

theorem geoDilate_snd (a : F) (x : DualNumber F) :
    (geoDilate a x).snd = a * x.snd := snd_map _ _

theorem geoDilate_inv (a : F) (x : DualNumber F) :
    geoDilate a x⁻¹ = (geoDilate a x)⁻¹ := by
  apply TrivSqZeroExt.ext
  · rw [geoDilate_fst,fst_inv,fst_inv,geoDilate_fst]
  · rw [geoDilate_snd,snd_inv,snd_inv,geoDilate_snd,geoDilate_fst]
    change a * -((x.fst⁻¹ * x.snd) * x.fst⁻¹) = -((x.fst⁻¹ * (a * x.snd)) * x.fst⁻¹)
    ring

theorem geoJet_smul (x v : I → F) (a : F) :
    geoJet x (a • v) = geoDilate a ∘ geoJet x v := by
  funext i
  apply TrivSqZeroExt.ext
  · exact (geoDilate_fst a (geoJet x v i)).symm
  · exact (geoDilate_snd a (geoJet x v i)).symm

theorem geoJet_split (x v w : I → F) (i : I) :
    JetSplit (geoJet x (v+w) i) (geoJet x v i) (geoJet x w i) := ⟨rfl,rfl,rfl⟩

theorem geoDilate_aeval (p : I → DualNumber F) (f : MvPolynomial I F) (a : F) :
    aeval (geoDilate a ∘ p) f = geoDilate a (aeval p f) :=
  (comp_aeval_apply p (geoDilate a) f).symm

def geoDeriv (x : I → F) (f : MvPolynomial I F) : (I → F) →ₗ[F] F where
  toFun v := (aeval (geoJet x v) f).snd
  map_add' v w := (jetSplit_poly (geoJet_split x v w) f).2.2
  map_smul' a v := by
    rw [geoJet_smul,geoDilate_aeval,geoDilate_snd]
    rfl

theorem geoDeriv_eval (x v : I → F) (f : MvPolynomial I F) :
    aeval (geoJet x v) f = (⟨eval x f,geoDeriv x f v⟩ : DualNumber F) :=
  TrivSqZeroExt.ext (jet_fst _ _) rfl

def geoAffineTangent (U : Ideal (MvPolynomial I F)) (x : I → F) : Submodule F (I → F) :=
  ⨅ f : U, LinearMap.ker (geoDeriv x f.val)

theorem geoAffineTangent_iff {U : Ideal (MvPolynomial I F)} {x v : I → F} :
    v ∈ geoAffineTangent U x ↔ ∀ f ∈ U, geoDeriv x f v = 0 := by
  simp only [geoAffineTangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

variable {P : A → I → F} {S : Set A} {x : A}

theorem geoAffineTangent_jet (hx : x ∈ S) {v : I → F} :
    v ∈ geoAffineTangent (locusIdeal P S) (P x) ↔ ConeJet P S x (geoJet (P x) v) := by
  rw [geoAffineTangent_iff]
  constructor
  · refine fun h => ⟨fun _ => rfl,fun f hf => ?_⟩
    rw [geoDeriv_eval,locus_eval P hf hx,h f hf]
    rfl
  · exact fun h f hf => congrArg TrivSqZeroExt.snd (h.2 f hf)

theorem geoAffineTangent_radial (hx : x ∈ S) :
    P x ∈ geoAffineTangent (locusIdeal P S) (P x) := by
  apply (geoAffineTangent_jet hx).mpr
  let a : DualNumber F := ⟨1,1⟩
  have he : geoJet (P x) (P x) = a • (fun i => inl (P x i) : I → DualNumber F) := by
    funext i
    change (⟨P x i,P x i⟩ : DualNumber F) = a * inl (P x i)
    apply TrivSqZeroExt.ext
    · exact (one_mul _).symm
    · change P x i = 1 * 0 + 1 * P x i
      simp
  exact ⟨fun _ => rfl,by rw [he]; exact (coneJet_const hx P).smul_zero _⟩

variable [AddCommGroup A] (H : KummerPresentation P)

theorem velocity_dilate (x : A) (p : I → DualNumber F) (a : F) :
    velocity H x (geoDilate a ∘ p) = a • velocity H x p := by
  funext i
  simp only [velocity,normJet,GeoMap.jet,Pi.smul_apply,smul_eq_mul,
    geoDilate_aeval,← geoDilate_inv,← map_mul,geoDilate_snd]

def geoInvariant (x : A) : (I → F) →ₗ[F] (I → F) where
  toFun v := velocity H x (geoJet (P x) v)
  map_add' v w := velocity_split H (geoJet_split _ _ _) x
  map_smul' a v := by rw [geoJet_smul,velocity_dilate]; rfl

def geoTangent (S : Set A) (x : A) : Submodule F (I → F) :=
  (geoAffineTangent (locusIdeal P S) (P x)).map (geoInvariant H x)

def geoLie := geoTangent H univ 0

theorem geoTangent_iff (hx : x ∈ S) {u : I → F} :
    u ∈ geoTangent H S x ↔ ∃ p, ConeJet P S x p ∧ velocity H x p = u := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(geoAffineTangent_jet hx).mp hv,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have he : geoJet (P x) (fun i => (p i).snd) = p :=
      funext fun i => TrivSqZeroExt.ext (hp.1 i).symm rfl
    refine ⟨fun i => (p i).snd,(geoAffineTangent_jet hx).mpr ?_,?_⟩
    · exact he.symm ▸ hp
    · change velocity H x (geoJet (P x) (fun i => (p i).snd)) = _
      rw [he]

theorem geoLie_iff {u : I → F} :
    u ∈ geoLie H ↔ ∃ p, ConeJet P univ 0 p ∧ normJet (H.entry 0) p = u := by
  rw [geoLie,geoTangent_iff H (mem_univ 0)]
  exact exists_congr fun p => and_congr_right fun hp => by rw [velocity_origin H hp]

theorem geoTangent_univ (x : A) : geoTangent H univ x = geoLie H := by
  ext u
  rw [geoLie,geoTangent_iff H (mem_univ _),geoTangent_iff H (mem_univ _)]
  constructor <;> rintro ⟨v,hv,rfl⟩ <;> exact velocity_transport H hv _

theorem geoTangent_le (hx : x ∈ S) : geoTangent H S x ≤ geoLie H := by
  rw [← geoTangent_univ H x]
  intro u hu
  obtain ⟨p,hp,rfl⟩ := (geoTangent_iff H hx).mp hu
  exact (geoTangent_iff H (mem_univ _)).mpr ⟨p,hp.ambient,rfl⟩

theorem transverse_tangent_sup [Fintype I] [CharZero F] (D : PolarizedModel P)
    (hs : IntegralProper P S) (ht : transverse P S)
    {T : Set A} (hT : T ⊆ S) (hd : S ⊆ @closure _ (zariski P) T) :
    (⨆ x : T, geoTangent D.toKummerPresentation S x.val) = geoLie D.toKummerPresentation := by
  refine le_antisymm (iSup_le fun x => geoTangent_le _ (hT x.prop)) ?_
  intro u hu
  obtain ⟨p,hp,rfl⟩ := (geoLie_iff _).mp hu
  refine (show Submodule.span F (geoDirections D.toKummerPresentation S T) ≤
    (⨆ x : T, geoTangent D.toKummerPresentation S x.val) from ?_)
    (transverse_velocity_span D hs ht hT hd hp)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,v,hv,rfl⟩
  exact Submodule.mem_iSup_of_mem ⟨x,hx⟩ ((geoTangent_iff _ (hT hx)).mpr ⟨v,hv,rfl⟩)

end
end Bogomolov
