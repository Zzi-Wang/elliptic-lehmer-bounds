import SchemeBridge.GenericTensor
import Bogomolov.ArithSatCriterion
import Mathlib.RingTheory.Localization.Away.Basic

open MvPolynomial
noncomputable section
namespace SchemeBridge
variable {I k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]

def overField (k : Type*) [Field k] [Algebra k F] (p : MvPolynomial I F) : Prop :=
  ∃ q : MvPolynomial I k, map (algebraMap k F) q = p

def generatedOver (k : Type*) [Field k] [Algebra k F] (U : Ideal (MvPolynomial I F)) : Prop :=
  U ≤ Ideal.span {p | p ∈ U ∧ overField k p}

omit [CharZero k] in
theorem agree_overField {A : Type*} [CommRing A] (a b : MvPolynomial I F →+* A)
    (hc : ∀ x : k, a (C (algebraMap k F x)) = b (C (algebraMap k F x)))
    (hx : ∀ i, a (X i) = b (X i)) {p : MvPolynomial I F} (hp : overField k p) :
    a p = b p := by
  obtain ⟨q,rfl⟩ := hp
  have he : a.comp (map (algebraMap k F)) = b.comp (map (algebraMap k F)) := by
    apply MvPolynomial.ringHom_ext
    · simpa only [RingHom.comp_apply,map_C] using hc
    · simpa only [RingHom.comp_apply,map_X] using hx
  exact RingHom.congr_fun he q

/-- A polynomial over k with a transcendental pencil parameter is a
generic section. On the chart where q is invertible, any solution in a
ring R factors through a reduced ring. -/
theorem generic_chart_factor {t : F} (ht : Transcendental k t)
    {U : Ideal (MvPolynomial I F)} (hU : U.IsRadical) (hd : generatedOver k U)
    {p q : MvPolynomial I F} (hp : overField k p) (hq : overField k q)
    {R : Type*} [CommRing R] (σ : MvPolynomial I F →+* R)
    (hs : U ≤ RingHom.ker σ) (hu : IsUnit (σ q)) (he : σ (C t * q - p) = 0)
    (a : MvPolynomial I F) (ha : a ∈ (U ⊔ Ideal.span {C t * q - p}).radical) :
    σ a = 0 := by
  let V := MvPolynomial I F ⧸ U
  let ρ : MvPolynomial I F →+* V := Ideal.Quotient.mk U
  let A := Localization.Away (ρ q)
  let e : MvPolynomial I F →+* A := (algebraMap V A).comp ρ
  have : IsReduced V := (Ideal.isRadical_iff_quotient_reduced U).mp hU
  have : IsReduced A := isReduced_localization V (Submonoid.powers (ρ q)) A
  let : Algebra k A := ((e.comp C).comp (algebraMap k F)).toAlgebra
  let g₀ : V →+* R := Ideal.Quotient.lift U σ (fun _ h => hs h)
  have hgu : IsUnit (g₀ (ρ q)) := hu
  let g : A →+* R := IsLocalization.Away.lift (ρ q) hgu
  have hg (w : MvPolynomial I F) : g (e w) = σ w :=
    IsLocalization.Away.lift_eq (ρ q) hgu (ρ w)
  have hu' : IsUnit (e q) := IsLocalization.Away.algebraMap_isUnit (ρ q)
  obtain ⟨v,hv⟩ := hu'.exists_right_inv
  let y := e p * v
  have hy : y * e q = e p := by rw [show y = e p * v from rfl,mul_assoc,mul_comm v,hv,mul_one]
  have ht' : (σ.comp C) t = g y := by
    apply hu.mul_left_inj.mp
    rw [RingHom.comp_apply,← hg q,← map_mul,hy,hg,hg]
    simpa only [map_sub,map_mul,sub_eq_zero] using he
  obtain ⟨S,rS,hred,i,j,π,hk,hij,hπ,hπ'⟩ := reduced_specialization ht y (σ.comp C) g
    (fun c => (hg (C (algebraMap k F c))).symm) ht'
  let l : MvPolynomial I F →+* S := eval₂Hom i (fun m => j (e (X m)))
  have hC (c : F) : l (C c) = i c := eval₂Hom_C .. 
  have hX (m : I) : l (X m) = j (e (X m)) := eval₂Hom_X' ..
  have hw (w : MvPolynomial I F) (h : overField k w) : l w = j (e w) :=
    agree_overField l (j.comp e) (fun c => (hC _).trans (hk c)) hX h
  have hh : U ⊔ Ideal.span {C t * q - p} ≤ RingHom.ker l := by
    apply sup_le
    · apply hd.trans
      apply Ideal.span_le.mpr
      rintro w ⟨hm,hd'⟩
      change l w = 0
      have hρ : ρ w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [hw w hd']
      simp [e,hρ]
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change l (C t * q - p) = 0
      rw [map_sub,map_mul,hC,hij,hw q hq,hw p hp,← map_mul,hy,sub_self]
  have hmap : π.comp l = σ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (congrArg π (hC c)).trans (hπ c)
    · intro m
      exact (congrArg π (hX m)).trans ((hπ' _).trans (hg _))
  obtain ⟨n,hn⟩ := ha
  have hl : l a = 0 :=
    IsNilpotent.eq_zero ⟨n,(map_pow l a n).symm.trans (hh hn)⟩
  rw [← hmap,RingHom.comp_apply,hl,map_zero]


theorem generic_chart_power {t : F} (ht : Transcendental k t)
    {U : Ideal (MvPolynomial I F)} (hU : U.IsRadical) (hd : generatedOver k U)
    {p q : MvPolynomial I F} (hp : overField k p) (hq : overField k q)
    {a : MvPolynomial I F} (ha : a ∈ (U ⊔ Ideal.span {C t * q - p}).radical) :
    ∃ n : ℕ, q^n * a ∈ U ⊔ Ideal.span {C t * q - p} := by
  let V := U ⊔ Ideal.span {C t * q - p}
  let ρ := Ideal.Quotient.mk V
  let A := Localization.Away (ρ q)
  let σ := (algebraMap _ A).comp ρ
  have hs : V ≤ RingHom.ker σ := by
    intro w hw
    change σ w = 0
    have h : ρ w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw
    simp [σ,h]
  have hu : IsUnit (σ q) := IsLocalization.Away.algebraMap_isUnit (ρ q)
  have he : σ (C t * q - p) = 0 :=
    hs ((le_sup_right : Ideal.span {C t * q - p} ≤ V) (Ideal.subset_span rfl))
  have hg := generic_chart_factor ht hU hd hp hq σ (le_sup_left.trans hs) hu he _ ha
  obtain ⟨⟨z,n,hn⟩,hz⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (ρ q)) A (ρ a)).mp hg
  refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change ρ (q^n * a) = 0
  change ρ q ^ n = z at hn
  rw [map_mul,map_pow,hn]
  exact hz

end SchemeBridge
end
