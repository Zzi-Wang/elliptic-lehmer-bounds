import Bogomolov.GeoTanRank

/-! Generic regularity in the projective presentation. For the
ambient abelian group, translation propagates regularity to every point. -/
namespace Bogomolov
open Filter TrivSqZeroExt MvPolynomial Set Module
noncomputable section
variable {I A F : Type*} [Field F] {P : A → I → F} {S : Set A}

theorem geo_scaled_point {x : A} (hx : x ∈ S) (c : F) :
    ∀ f ∈ locusIdeal P S, eval (c • P x) f = 0 := by
  suffices locusIdeal P S ≤ RingHom.ker (eval (c • P x)) from fun _ hf => this hf
  apply Ideal.span_le.mpr
  rintro f ⟨⟨d,hd⟩,he⟩
  change eval (c • P x) f = 0
  rw [hd.eval_smul,he ⟨x,hx⟩,mul_zero]

theorem geo_affine_scale_le {x : I → F} (hx : ∀ f ∈ locusIdeal P S, eval x f = 0)
    {a : F} (ha : a ≠ 0) :
    geoAffineTangent (locusIdeal P S) x ≤ geoAffineTangent (locusIdeal P S) (a • x) := by
  intro v hv
  have hv' := Submodule.smul_mem _ a⁻¹ hv
  have he : geoJet (a • x) v = (inl a : DualNumber F) • geoJet x (a⁻¹ • v) := by
    funext i
    change geoJet (a • x) v i = (inl a : DualNumber F) * geoJet x (a⁻¹ • v) i
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul,snd_inl,fst_inl,zero_mul,add_zero]
      exact (mul_inv_cancel_left₀ ha _).symm
  have hsub : locusIdeal P S ≤ RingHom.ker (aeval (geoJet (a • x) v)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro f ⟨⟨n,hn⟩,h⟩
    have hf : f ∈ locusIdeal P S := Ideal.subset_span ⟨⟨n,hn⟩,h⟩
    change aeval (geoJet (a • x) v) f = 0
    rw [he,jet_homogeneous_smul hn,geoDeriv_eval,hx f hf,geoAffineTangent_iff.mp hv' f hf]
    exact mul_zero _
  exact geoAffineTangent_iff.mpr fun _ hf =>
    congrArg TrivSqZeroExt.snd (show aeval (geoJet (a • x) v) _ = 0 from hsub hf)

theorem geo_affine_scale {x : A} (hx : x ∈ S) {a : F} (ha : a ≠ 0) :
    geoAffineTangent (locusIdeal P S) (a • P x) =
      geoAffineTangent (locusIdeal P S) (P x) := by
  refine le_antisymm ?_ (geo_affine_scale_le (fun _ hf => locus_eval P hf hx) ha)
  have h := geo_affine_scale_le (P := P) (geo_scaled_point hx a) (inv_ne_zero ha)
  rwa [inv_smul_smul₀ ha] at h

def geoRegular (P : A → I → F) (S : Set A) : Set A :=
  {x | x ∈ S ∧ finrank F (geoAffineTangent (locusIdeal P S) (P x)) = dimension P S + 1}

def geoRegularOpen (P : A → I → F) (S : Set A) : Set A :=
  S \ @closure _ (zariski P) (S \ geoRegular P S)

variable [Finite I] [CharZero F] [IsAlgClosed F]

theorem geo_regular_meets_dense (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsIrreducible _ (zariski P) S) (hS : @IsClosed _ (zariski P) S)
    {T : Set A} (ht : T ⊆ S) (hd : S ⊆ @closure _ (zariski P) T) :
    (T ∩ geoRegular P S).Nonempty := by
  obtain ⟨j,hj⟩ := geo_cone_basis hc hn hs hS
  let Q := fun y : T × F => y.2 • P y.1
  have hd' : S ⊆ @closure _ (zariski P) (range (Subtype.val : T → A)) := by
    rw [Subtype.range_coe]
    exact hd
  obtain ⟨l,hl⟩ := geo_generic_filter (Q := Q) (locus_prime hs) (geo_cone_dense hd')
  have hr := geo_generic_rank (locus_prime hs)
    (Q := Q) (fun y => geo_scaled_point (ht y.1.prop) y.2) hl hj
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
  have hne : X i ∉ locusIdeal P S :=
    fun h => hi (by simpa using locus_eval P h hx)
  obtain ⟨y,hy,hy'⟩ := (hr.and (hl _ hne)).exists
  simp only [eval_X,Q,Pi.smul_apply,smul_eq_mul] at hy'
  rw [Fintype.card_fin] at hy
  have h := geo_affine_scale (P := P) (ht y.1.prop) (left_ne_zero_of_mul hy')
  unfold Q at hy
  rw [h] at hy
  exact ⟨y.1,y.1.prop,ht y.1.prop,hy⟩

omit [Finite I] [CharZero F] [IsAlgClosed F] in
theorem geoRegularOpen_subset (P : A → I → F) (S : Set A) :
    geoRegularOpen P S ⊆ geoRegular P S := by
  let _ := zariski P
  intro x hx
  by_contra h
  exact hx.2 (subset_closure (show x ∈ S \ geoRegular P S from ⟨hx.1,h⟩))

theorem geoRegularOpen_dense (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsIrreducible _ (zariski P) S) (hS : @IsClosed _ (zariski P) S) :
    S ⊆ @closure _ (zariski P) (geoRegularOpen P S) := by
  let _ := zariski P
  let T := S \ geoRegular P S
  have ht : ¬ S ⊆ closure T := by
    intro h
    obtain ⟨_,ha,hb⟩ := geo_regular_meets_dense hc hn hs hS (show T ⊆ S from sdiff_subset) h
    exact ha.2 hb
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp ht
  intro y hy
  rw [mem_closure_iff]
  intro U hU hy'
  obtain ⟨a,ha,ha',ha''⟩ := hs.2 U (closure T)ᶜ hU isClosed_closure.isOpen_compl
    ⟨y,hy,hy'⟩ ⟨x,hx,hx'⟩
  exact ⟨a,ha',ha,ha''⟩

variable [AddCommGroup A]

theorem geoLie_rank (D : PolarizedModel P) :
    finrank F (geoLie D.toKummerPresentation) = ambientDim P := by
  let _ := zariski P
  obtain ⟨x,hx,_,he⟩ := geo_regular_meets_dense D.closed D.nonzero D.integral isClosed_univ
    (Subset.refl univ) subset_closure
  have h := geoTangent_rank D.toKummerPresentation hx
  rw [geoTangent_univ,he] at h
  exact Nat.add_right_cancel h

theorem geo_ambient_regular (D : PolarizedModel P) :
    geoRegular P univ = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨mem_univ _,?_⟩
  rw [← geoTangent_rank D.toKummerPresentation (mem_univ x),geoTangent_univ,geoLie_rank D]
  rfl

omit [CharZero F] [IsAlgClosed F] in
theorem geoTangent_regular (H : KummerPresentation P) {x : A} (hx : x ∈ geoRegular P S) :
    finrank F (geoTangent H S x) = dimension P S :=
  Nat.add_right_cancel ((geoTangent_rank H hx.1).trans hx.2)

theorem geo_regular_tangent_sup [Fintype I] (D : PolarizedModel P) (hs : IntegralProper P S)
    (ht : transverse P S) :
    (⨆ x : geoRegularOpen P S, geoTangent D.toKummerPresentation S x.val) =
      geoLie D.toKummerPresentation :=
  transverse_tangent_sup D hs ht sdiff_subset
    (geoRegularOpen_dense D.closed D.nonzero hs.integral hs.closed)

end
end Bogomolov
