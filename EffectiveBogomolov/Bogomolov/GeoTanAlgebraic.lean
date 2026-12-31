import Bogomolov.GeoTanIndependence

/-! First-order uniqueness over a transcendence basis. The argument
works over a domain before passing to its fraction field. -/
namespace Bogomolov
open TrivSqZeroExt Polynomial Set
noncomputable section
variable {R B K F J : Type*} [CommRing R] [CommRing B] [Field K] [Field F]

theorem geo_simple_relation [IsDomain R] [CharZero R] [Algebra R B]
    (hinj : Function.Injective (algebraMap R B)) {x : B} (h : IsAlgebraic R x) :
    ∃ p : Polynomial R, aeval x p = 0 ∧ aeval x (derivative p) ≠ 0 := by
  classical
  let P := fun n => ∃ p : Polynomial R, p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree = n
  have he : ∃ n, P n := by
    obtain ⟨p,hp,he⟩ := h
    exact ⟨_,p,hp,he,rfl⟩
  obtain ⟨p,hp,hz,hn⟩ := Nat.find_spec he
  have hn' : p.natDegree ≠ 0 := by
    intro ha
    obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp ha
    rw [aeval_C] at hz
    exact hp (by rw [hinj (hz.trans (map_zero _).symm),map_zero])
  refine ⟨p,hz,fun hd => ?_⟩
  have hd' : derivative p ≠ 0 := mt derivative_eq_zero.mp hn'
  exact (natDegree_derivative_lt hn').not_ge
    (hn.le.trans (Nat.find_min' he ⟨derivative p,hd',hd,rfl⟩))

theorem geo_poly_chain [Algebra R B] (φ : B →+* DualNumber K)
    (hc : ∀ a : R, (φ (algebraMap R B a)).snd = 0) (x : B) (p : Polynomial R) :
    (φ (aeval x p)).snd = (φ (aeval x (derivative p))).fst * (φ x).snd := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C,hc,derivative_C,map_zero,fst_zero,zero_mul]
  | add p q hp hq => rw [map_add,map_add,snd_add,hp,hq,map_add,map_add,map_add,fst_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    rw [map_mul,map_mul,DualNumber.snd_mul,ih]
    simp only [map_add,map_mul,aeval_X,fst_add,fst_mul]
    ring

theorem geo_hom_unique [IsDomain B] [Algebra F B] [CharZero F]
    {v : J → B} (hb : IsTranscendenceBasis F v) (φ : B →+* DualNumber K)
    (hinj : ∀ a, (φ a).fst = 0 → a = 0)
    (hc : ∀ a : F, (φ (algebraMap F B a)).snd = 0)
    (hv : ∀ j, (φ (v j)).snd = 0) (x : B) : (φ x).snd = 0 := by
  let R := Algebra.adjoin F (range v)
  have hR (a : B) (ha : a ∈ R) : (φ a).snd = 0 := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨j,rfl⟩ := ha; exact hv j
    | algebraMap a => exact hc a
    | add a b _ _ ha hb => rw [map_add,snd_add,ha,hb,zero_add]
    | mul a b _ _ ha hb => rw [map_mul,DualNumber.snd_mul,ha,hb,zero_mul,mul_zero,zero_add]
  have _ : CharZero R := charZero_of_injective_algebraMap (R := F) (algebraMap F R).injective
  have h : IsAlgebraic R x := hb.isAlgebraic.isAlgebraic x
  obtain ⟨p,hp,hd⟩ := geo_simple_relation (R := R) (show Function.Injective (algebraMap R B) from Subtype.val_injective) h
  have he := geo_poly_chain (R := R) φ (fun a => hR _ a.prop) x p
  rw [hp,map_zero,snd_zero,eq_comm,mul_eq_zero] at he
  exact he.resolve_left fun h => hd (hinj _ h)

end
end Bogomolov
