import SchemeBridge.Obstruction
import Mordell.AlgebraicGeometry.Ample
import Mordell.Height.Class.Uniqueness
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic

/-! Symmetric ample classes specified directly in the rational Picard
group. Clearing torsion gives a symmetric integral ample representative.
Common powers compare the geometric degrees of any two representatives. -/

open CategoryTheory AlgebraicGeometry Stacks.Picard
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A]

theorem integral_tmul_equal {M : Type*} [AddCommGroup M] {x y : M}
    (h : (1:ℚ) ⊗ₜ[ℤ] x = (1:ℚ) ⊗ₜ[ℤ] y) :
    ∃ n : ℕ, 0 < n ∧ n • x = n • y := by
  have hz : (x-y) ⊗ₜ[ℤ] (1:ℚ) = 0 := by
    have hu := congrArg (TensorProduct.comm ℤ ℚ M) h
    rw [TensorProduct.comm_tmul,TensorProduct.comm_tmul] at hu
    rw [TensorProduct.sub_tmul,hu,sub_self]
  obtain ⟨n,hn,he⟩ := Faltings.exists_nsmul_eq_zero_of_tmul_one_eq_zero hz
  rw [smul_sub,sub_eq_zero] at he
  exact ⟨n,hn,he⟩

theorem rational_tmul_scale {M : Type*} [AddCommGroup M] {n : ℕ} (hn : 0 < n)
    (x : M) : n • (((n:ℚ)⁻¹) ⊗ₜ[ℤ] x) = (1:ℚ) ⊗ₜ[ℤ] x := by
  rw [TensorProduct.smul_tmul',nsmul_eq_mul,mul_inv_cancel₀ (by positivity : (n:ℚ) ≠ 0)]

theorem rational_tmul_eq {M : Type*} [AddCommGroup M] {n : ℕ} (hn : 0 < n)
    (x : M) {c : ℚ ⊗[ℤ] M} (h : n • c = (1:ℚ) ⊗ₜ[ℤ] x) :
    ((n:ℚ)⁻¹) ⊗ₜ[ℤ] x = c := by
  have h' := congrArg (fun y : ℚ ⊗[ℤ] M => (n:ℚ)⁻¹ • y) h.symm
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by positivity : (n:ℚ) ≠ 0)] at h'
  exact h'

theorem rational_tmul_denominator {M : Type*} [AddCommGroup M] {n : ℕ} (hn : 0 < n)
    (x : M) : (n:ℤ) • TensorProduct.comm ℤ ℚ M (((n:ℚ)⁻¹) ⊗ₜ[ℤ] x) = x ⊗ₜ[ℤ] (1:ℚ) := by
  rw [natCast_zsmul,← map_nsmul,rational_tmul_scale hn,TensorProduct.comm_tmul]

theorem rational_tmul_invariant {M : Type*} [AddCommGroup M] (τ : M →+ M)
    {d : ℕ} (hd : 0 < d) (x : M) {c : ℚ ⊗[ℤ] M}
    (h : (d:ℤ) • TensorProduct.comm ℤ ℚ M c = x ⊗ₜ[ℤ] (1:ℚ))
    (hs : τ.toIntLinearMap.baseChange ℚ c = c) :
    ∃ n : ℕ, 0 < n ∧ τ (n • x) = n • x ∧ (((n*d:ℕ):ℚ)⁻¹) ⊗ₜ[ℤ] (n • x) = c := by
  have hc : d • c = (1:ℚ) ⊗ₜ[ℤ] x := by
    apply (TensorProduct.comm ℤ ℚ M).injective
    rw [map_nsmul,TensorProduct.comm_tmul]
    rwa [natCast_zsmul] at h
  have hu : (1:ℚ) ⊗ₜ[ℤ] τ x = (1:ℚ) ⊗ₜ[ℤ] x := by
    change τ.toIntLinearMap.baseChange ℚ ((1:ℚ) ⊗ₜ[ℤ] x) = _
    rw [← hc,map_nsmul,hs]
  obtain ⟨n,hn,he⟩ := integral_tmul_equal hu
  refine ⟨n,hn,by rw [map_nsmul,he],rational_tmul_eq (mul_pos hn hd) _ ?_⟩
  rw [mul_smul,hc,TensorProduct.tmul_smul]

theorem rational_common_multiple {M : Type*} [AddCommGroup M] (x y : M) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l)
    (h : ((k:ℚ)⁻¹) ⊗ₜ[ℤ] x = ((l:ℚ)⁻¹) ⊗ₜ[ℤ] y) :
    ∃ n : ℕ, 0 < n ∧ (n*l) • x = (n*k) • y := by
  have he : (1:ℚ) ⊗ₜ[ℤ] (l • x) = (1:ℚ) ⊗ₜ[ℤ] (k • y) := by
    rw [TensorProduct.tmul_smul,TensorProduct.tmul_smul,
      ← rational_tmul_scale hk,← rational_tmul_scale hl,h,smul_comm]
  obtain ⟨n,hn,hu⟩ := integral_tmul_equal he
  exact ⟨n,hn,by rw [mul_smul,mul_smul,hu]⟩

theorem ample_iff_height_ample {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProjectiveVariety K f] (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] :
    Scheme.Modules.IsAmple X M ↔ Faltings.IsAmple f M := by
  rw [← Stacks.AmpleBridge.isAmple_iff_isAmple,
    Stacks.AmpleRelativeFiniteType.isAmple_iff_exists_hasImmersionTwistOver f M]
  constructor
  · rintro ⟨d,hd,n,i,hi,hf,he⟩
    have hi' : i ≫ projMap K n = f := hf
    have hp : IsProper (i ≫ projMap K n) := by rw [hi']; infer_instance
    have : IsProper i := IsProper.of_comp _ (projMap K n)
    have hc := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
    exact ⟨d,by exact_mod_cast hd,n,⟨i,hc,hf⟩,he⟩
  · rintro ⟨d,hd,n,i,he⟩
    obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
    have := i.isClosedImmersion
    exact ⟨d,by exact_mod_cast hd,n,i.hom,inferInstance,i.hom_over,he⟩

theorem ample_picard_power {X : Scheme.{u}} (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (n : ℕ) :
    bundlePic (Stacks.Ample.tensorPowModule X M n) = n • bundlePic M := by
  let hM := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry X.presheaf _ M inferInstance
  have ht : X.picardClass (Stacks.Ample.tensorPowModule X M n) inferInstance =
      (n:ℤ) • X.picardClass M hM :=
    ((X.picardClass_eq_iff _ _ _ _).mpr
      ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso X M n).symm⟩).trans
      (Stacks.SheafOfModules.picardClass_schemeTensorPower X M hM n)
  rw [natCast_zsmul] at ht
  exact ht

variable [IsProjectiveVariety K A.hom] {c : ℚ ⊗[ℤ] ofScheme A.left}

omit [IsAbelianVariety K A] in
theorem Polarization.rational_ample (L : Polarization A) :
    Faltings.IsAmpleClass A.hom (TensorProduct.comm ℤ ℚ _ L.rational) := by
  let hL := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  refine ⟨(L.denominator:ℤ),L.bundle,hL,by exact_mod_cast L.positive,
    (ample_iff_height_ample A.hom L.bundle).mp L.ample,?_⟩
  exact rational_tmul_denominator L.positive L.pic

theorem polarization_of_rational_ample
    (ha : Faltings.IsAmpleClass A.hom (TensorProduct.comm ℤ ℚ _ c))
    (hs : Faltings.IsEvenClass K A c) :
    ∃ L : Polarization A, L.rational = c := by
  obtain ⟨d,M,hM,hd,ha',he⟩ := ha
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
  have hd' : 0 < d := by omega
  let τ := schemePullbackClassHom (GrpObj.inv (X := A)).left
  obtain ⟨n,hn,h,hc⟩ := rational_tmul_invariant τ hd' (bundlePic M) (c := c) he hs
  let N := Stacks.Ample.tensorPowModule A.left M n
  let hN := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry A.left.presheaf _ N inferInstance
  have ht : A.left.picardClass N hN = n • bundlePic M := ample_picard_power M n
  have hA : Scheme.Modules.IsAmple A.left N := by
    rw [← Stacks.AmpleBridge.isAmple_iff_isAmple]
    exact Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple M n hn
      ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr
        ((ample_iff_height_ample A.hom M).mpr ha'))
  have hS : Stacks.SheafOfModules.pullbackPicardClass (GrpObj.inv (X := A)).left N hN =
      A.left.picardClass N hN := by
    have hg : τ (A.left.picardClass N hN) = A.left.picardClass N hN := by
      rw [ht,h]
    exact (Stacks.Picard.pullbackClass_classOf
      (GrpObj.inv (X := A)).left.toLRSHom.toShHom N hN).symm.trans hg
  refine ⟨⟨N,hN,hA,hS,n*d,mul_pos hn hd'⟩,?_⟩
  change (((n*d:ℕ):ℚ)⁻¹) ⊗ₜ[ℤ] (A.left.picardClass N hN) = c
  rw [ht,hc]

theorem polarization_rational_iff (c : ℚ ⊗[ℤ] ofScheme A.left) :
    (∃ L : Polarization A, L.rational = c) ↔
      Faltings.IsAmpleClass A.hom (TensorProduct.comm ℤ ℚ _ c) ∧ Faltings.IsEvenClass K A c := by
  constructor
  · rintro ⟨L,rfl⟩
    exact ⟨L.rational_ample,L.even⟩
  · exact fun h => polarization_of_rational_ample h.1 h.2

variable {L M : Polarization A}

omit [IsProjectiveVariety K A.hom] [IsAbelianVariety K A] in
theorem Polarization.common_multiple (h : L.rational = M.rational) :
    ∃ n : ℕ, 0 < n ∧ (n*M.denominator) • L.pic = (n*L.denominator) • M.pic :=
  rational_common_multiple L.pic M.pic L.positive M.positive h

omit [IsAbelianVariety K A] in
theorem Polarization.embedding_multiple (L : Polarization A) (d : ℕ) (hd : 0 < d) :
    ∃ (k n : ℕ) (φ : Faltings.ProjectiveEmbedding A.hom n), 0 < k ∧
      mapPic φ.hom = (k*d) • L.pic := by
  let _ := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ L.invertible
  have ham := (Stacks.AmpleBridge.isAmple_iff_isAmple A.left L.bundle).mpr L.ample
  obtain ⟨k,hk,h⟩ := (Stacks.AmpleRelativeFiniteType.isAmple_iff_eventually_hasImmersionTwistOver
    A.hom L.bundle).mp ham
  obtain ⟨n,i,hi,hf,⟨he⟩⟩ := h (k*d) (Nat.le_mul_of_pos_right _ hd)
  have hi' : i ≫ projMap K n = A.hom := hf
  have hp : IsProper (i ≫ projMap K n) := by rw [hi']; infer_instance
  have : IsProper i := IsProper.of_comp _ (projMap K n)
  have hc := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  refine ⟨k,n,⟨i,hc,hf⟩,hk,?_⟩
  change mapPic i = _
  unfold mapPic hyperPic
  rw [← bundlePic_pull]
  exact (bundlePic_iso.mpr ⟨he.symm⟩).trans (ample_picard_power L.bundle (k*d))

omit [IsAbelianVariety K A] in
theorem Polarization.embedding_common (h : L.rational = M.rational) :
    ∃ (k l n : ℕ) (φ : Faltings.ProjectiveEmbedding A.hom n),
      0 < k ∧ 0 < l ∧ mapPic φ.hom = k • L.pic ∧
      mapPic φ.hom = l • M.pic ∧ k*L.denominator = l*M.denominator := by
  obtain ⟨d,hd,he⟩ := Polarization.common_multiple h
  obtain ⟨k,n,φ,hk,hφ⟩ := L.embedding_multiple (d*M.denominator) (mul_pos hd M.positive)
  refine ⟨k*(d*M.denominator),k*(d*L.denominator),n,φ,
    mul_pos hk (mul_pos hd M.positive),mul_pos hk (mul_pos hd L.positive),hφ,?_,by ring⟩
  rw [hφ,mul_smul k,he,← mul_smul]

variable [IsAlgClosed K]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.volume_congr (h : L.rational = M.rational) :
    L.volume = M.volume := by
  let _ := abelian_projective A
  obtain ⟨k,l,n,φ,hk,hl,hφ,hψ,he⟩ := Polarization.embedding_common h
  rw [coord_volume_eq φ L hk hφ,coord_volume_eq φ M hl hψ,he]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.degree_congr (h : L.rational = M.rational) :
    L.degree = M.degree := by
  let _ := abelian_projective A
  obtain ⟨k,l,n,φ,hk,hl,hφ,hψ,he⟩ := Polarization.embedding_common h
  funext Z
  rw [coord_degree_eq φ L hk hφ,coord_degree_eq φ M hl hψ,he]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.obstruction_congr (h : L.rational = M.rational) :
    L.obstruction = M.obstruction := by
  funext X
  unfold Polarization.obstruction Polarization.obstructionRatio
  rw [Polarization.volume_congr h,Polarization.degree_congr h]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.height_congr (h : L.rational = M.rational) :
    L.height = M.height := by
  apply M.height_unique
  rw [← h]
  exact L.height_spec

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.minimum_congr (h : L.rational = M.rational) :
    L.minimum = M.minimum := by
  funext X
  unfold Polarization.minimum
  rw [Polarization.height_congr h]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.bound_congr (h : L.rational = M.rational) (X : Subvar A.left) :
    PaperVBound A L X ↔ PaperVBound A M X := by
  rw [PaperVBound,PaperVBound,Polarization.obstruction_congr h,Polarization.minimum_congr h]

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.degree_bound_congr (h : L.rational = M.rational) (X : Subvar A.left) :
    PaperVDegreeBound A L X ↔ PaperVDegreeBound A M X := by
  rw [PaperVDegreeBound,PaperVDegreeBound,Polarization.volume_congr h,
    Polarization.degree_congr h,Polarization.minimum_congr h]

omit [IsProjectiveVariety K A.hom] in
theorem paperV_iff_rational_ample :
    let _ := abelian_projective A
    PaperV A ↔ ∀ c : ℚ ⊗[ℤ] ofScheme A.left,
      Faltings.IsAmpleClass A.hom (TensorProduct.comm ℤ ℚ _ c) → Faltings.IsEvenClass K A c →
      ∃ L : Polarization A, L.rational = c ∧
        ∀ X : Subvar A.left, proper A X → 0 < dim X.val.subscheme → schemeTransverse A X →
          PaperVBound A L X ∧ PaperVDegreeBound A L X := by
  let _ := abelian_projective A
  constructor
  · intro h c ha hs
    obtain ⟨L,hL⟩ := polarization_of_rational_ample ha hs
    refine ⟨L,hL,fun X hx hd ht => ?_⟩
    have hX := h L X hx hd ht
    exact ⟨hX,paperV_degree_corollary L X hx hX⟩
  · intro h L X hx hd ht
    obtain ⟨M,hM,hX⟩ := h L.rational L.rational_ample L.even
    exact (Polarization.bound_congr hM X).mp (hX X hx hd ht).1

end SchemeBridge
end
