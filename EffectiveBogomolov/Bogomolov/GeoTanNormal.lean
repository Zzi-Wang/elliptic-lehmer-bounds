import Bogomolov.GeoTanKernel

/-! Polynomial equations straightening the tangent space. At a point p
they agree with a linear projection on the cone, while their derivative
in the whole affine space is the identity. -/
namespace Bogomolov
open Set Module TrivSqZeroExt MvPolynomial
noncomputable section
variable {I F : Type*} [Field F]

theorem geoDeriv_add (x : I → F) (f g : MvPolynomial I F) :
    geoDeriv x (f+g) = geoDeriv x f + geoDeriv x g := by
  ext v
  change (aeval (geoJet x v) (f+g)).snd = _
  rw [map_add,snd_add]
  rfl

theorem geoDeriv_smul (x : I → F) (f : MvPolynomial I F) (a : F) :
    geoDeriv x (a • f) = a • geoDeriv x f := by
  ext v
  change (aeval (geoJet x v) (a • f)).snd = _
  rw [MvPolynomial.smul_eq_C_mul,map_mul,aeval_C,TrivSqZeroExt.algebraMap_eq_inl,
    DualNumber.snd_mul,fst_inl,snd_inl,zero_mul,add_zero]
  rfl

theorem geoDeriv_mul (x v : I → F) (f g : MvPolynomial I F) :
    geoDeriv x (f*g) v = eval x f * geoDeriv x g v + geoDeriv x f v * eval x g := by
  change (aeval (geoJet x v) (f*g)).snd = _
  rw [map_mul,DualNumber.snd_mul,geoDeriv_eval,geoDeriv_eval]
  rfl

theorem geoDeriv_X (x v : I → F) (i : I) : geoDeriv x (X i) v = v i := by
  change (aeval (geoJet x v) (X i : MvPolynomial I F)).snd = _
  rw [aeval_X]
  rfl

theorem geoDeriv_C (x v : I → F) (a : F) : geoDeriv x (C a) v = 0 := by
  change (aeval (geoJet x v) (C a)).snd = _
  rw [aeval_C,TrivSqZeroExt.algebraMap_eq_inl,snd_inl]

def geoDifferential (x : I → F) : MvPolynomial I F →ₗ[F] Dual F (I → F) where
  toFun := geoDeriv x
  map_add' := geoDeriv_add x
  map_smul' a f := geoDeriv_smul x f a

theorem geoAffineTangent_coannihilator (U : Ideal (MvPolynomial I F)) (x : I → F) :
    geoAffineTangent U x = ((U.restrictScalars F).map (geoDifferential x)).dualCoannihilator := by
  ext v
  rw [geoAffineTangent_iff,Submodule.mem_dualCoannihilator]
  constructor
  · rintro h _ ⟨f,hf,rfl⟩
    exact h f hf
  · exact fun h f hf => h _ ⟨f,hf,rfl⟩

theorem geo_normal [Finite I] (U : Ideal (MvPolynomial I F)) (x : I → F)
    (φ : Dual F (I → F)) (hφ : ∀ v ∈ geoAffineTangent U x, φ v = 0) :
    ∃ f ∈ U, geoDeriv x f = φ := by
  have h := (Submodule.mem_dualAnnihilator φ).mpr hφ
  rw [geoAffineTangent_coannihilator,Subspace.dualCoannihilator_dualAnnihilator_eq] at h
  exact h

theorem geo_projection_pivot (V : Submodule F (I → F)) {p : I → F} (hp : p ∈ V)
    {i : I} (hi : p i ≠ 0) :
    ∃ π : (I → F) →ₗ[F] (I → F),
      (∀ x, π x ∈ V) ∧ (∀ x ∈ V, π x = x) ∧ (∀ x, π x i = x i) := by
  obtain ⟨W,hW⟩ := V.exists_isCompl
  let L := V.projection W hW
  let c : Dual F (I → F) := (p i)⁻¹ • ((LinearMap.proj i).comp (LinearMap.id - L))
  refine ⟨L + c.smulRight p,fun x => ?_,fun x hx => ?_,fun x => ?_⟩
  · exact V.add_mem (Submodule.projection_apply_mem hW x) (V.smul_mem _ hp)
  · have he : L x = x := Submodule.projection_apply_left hW ⟨x,hx⟩
    change L x + ((p i)⁻¹ * (x i - L x i)) • p = x
    rw [he,sub_self,mul_zero,zero_smul,add_zero]
  · change L x i + ((p i)⁻¹ * (x i - L x i)) * p i = x i
    field_simp
    ring

variable [Fintype I]

def geoLinearForm (φ : Dual F (I → F)) : MvPolynomial I F :=
  ∑ i, φ (Pi.basisFun F I i) • (X i : MvPolynomial I F)

theorem geoLinearForm_eval (φ : Dual F (I → F)) (x : I → F) :
    eval x (geoLinearForm φ) = φ x := by
  have he := congrArg φ ((Pi.basisFun F I).sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at he
  simp only [geoLinearForm,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,eval_X]
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans he

theorem geoLinearForm_deriv (φ : Dual F (I → F)) (x : I → F) :
    geoDeriv x (geoLinearForm φ) = φ := by
  change geoDifferential x (geoLinearForm φ) = φ
  rw [geoLinearForm,map_sum]
  ext v
  rw [LinearMap.sum_apply,← geoLinearForm_eval φ v]
  simp only [geoLinearForm,map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change φ _ * geoDeriv x (X i) v = _
  rw [geoDeriv_X,MvPolynomial.smul_eq_C_mul,map_mul,eval_X,eval_C]

def geoPoly (G : I → MvPolynomial I F) (x : I → F) := fun i => eval x (G i)

def geoDPoly (G : I → MvPolynomial I F) (x : I → F) :
    (I → F) →ₗ[F] (I → F) := LinearMap.pi fun i => geoDeriv x (G i)

structure GeoNormal (U : Ideal (MvPolynomial I F)) (p : I → F) (i : I) where
  π : (I → F) →ₗ[F] (I → F)
  mem : ∀ x, π x ∈ geoAffineTangent U p
  fixes : ∀ x ∈ geoAffineTangent U p, π x = x
  pivot : ∀ x, π x i = x i
  G : I → MvPolynomial I F
  coincide : ∀ x, (∀ f ∈ U, eval x f = 0) → geoPoly G x = π x
  tangent : ∀ x v, v ∈ geoAffineTangent U x → geoDPoly G x v = π v
  initial : geoDPoly G p = LinearMap.id

theorem geo_normal_exists (U : Ideal (MvPolynomial I F)) {p : I → F}
    (hp : p ∈ geoAffineTangent U p) {i : I} (hi : p i ≠ 0) : Nonempty (GeoNormal U p i) := by
  obtain ⟨π,hπ,hf,hi'⟩ := geo_projection_pivot _ hp hi
  let t : I → Dual F (I → F) := fun j => (LinearMap.proj j).comp π
  have hn (j : I) : ∃ f ∈ U, geoDeriv p f = LinearMap.proj j - t j := by
    apply geo_normal
    intro v hv
    change v j - π v j = 0
    rw [hf v hv,sub_self]
  choose g hg hd using hn
  let G := fun j => geoLinearForm (t j) + g j
  refine ⟨⟨π,hπ,hf,hi',G,?_,?_,?_⟩⟩
  · intro x hx
    funext j
    unfold geoPoly G
    rw [map_add,geoLinearForm_eval,hx _ (hg j),add_zero]
    rfl
  · intro x v hv
    funext j
    change geoDeriv x (geoLinearForm (t j) + g j) v = _
    rw [geoDeriv_add,geoLinearForm_deriv,LinearMap.add_apply,
      geoAffineTangent_iff.mp hv _ (hg j),add_zero]
    rfl
  · ext v j
    change geoDeriv p (geoLinearForm (t j) + g j) v = _
    rw [geoDeriv_add,geoLinearForm_deriv,hd,add_sub_cancel]
    rfl

end
end Bogomolov
