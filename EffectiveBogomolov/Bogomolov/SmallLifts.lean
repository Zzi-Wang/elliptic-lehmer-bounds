import Bogomolov.IntegralHeight
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nullstellensatz

/-! Bounded-height points meet every nonempty basic open in an affine
integral algebraic set over an algebraic closure of ℚ. A single bound works
for all the opens of the given set. -/
namespace Bogomolov
open MvPolynomial
noncomputable section

variable {I J F : Type*} [Field F] [IsAlgClosed F] [Finite I]
    {U : Ideal (MvPolynomial I F)}

theorem quotient_point (Q : Ideal (MvPolynomial I F ⧸ U)) [Q.IsMaximal] :
    ∃ v : (MvPolynomial I F ⧸ U) →ₐ[F] F, ∀ x ∈ Q, v x = 0 := by
  have h := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk U)
    (K := Q) Ideal.Quotient.mk_surjective
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal F h
  have hv (f : MvPolynomial I F) (hf : Ideal.Quotient.mk U f ∈ Q) :
      aeval z f = 0 := by
    apply (mem_vanishingIdeal_singleton_iff z f).mp
    rw [← hz]
    exact hf
  have hU (f : MvPolynomial I F) (hf : f ∈ U) : aeval z f = 0 :=
    hv f (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q.zero_mem)
  refine ⟨Ideal.Quotient.liftₐ U (aeval z) hU, fun x hx => ?_⟩
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hv f hx

variable (g : MvPolynomial J F →ₐ[F] (MvPolynomial I F ⧸ U))

theorem lift_eval (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral)
    (y : J → F) :
    ∃ v : (MvPolynomial I F ⧸ U) →ₐ[F] F, v.toRingHom.comp g.toRingHom = eval y := by
  let _ : Algebra (MvPolynomial J F) (MvPolynomial I F ⧸ U) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial J F) (MvPolynomial I F ⧸ U) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial J F) (MvPolynomial I F ⧸ U) :=
    algebraMap_isIntegral_iff.mp hint
  let P := RingHom.ker (eval y)
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a,eval_C a⟩
  obtain ⟨Q,hQ,hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := MvPolynomial I F ⧸ U) P
  obtain ⟨v,hv⟩ := quotient_point Q
  refine ⟨v,RingHom.ext fun p => ?_⟩
  have hp : p - C (eval y p) ∈ P := RingHom.mem_ker.mpr (by simp)
  rw [Ideal.over_def Q P, Ideal.mem_under] at hp
  have hh := hv (g (p - C (eval y p))) hp
  have hC (c : F) : v (g (C c)) = c := (v.comp g).commutes c
  rw [map_sub,map_sub,hC,sub_eq_zero] at hh
  exact hh

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem small_lift [U.IsPrime] (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral)
    {a : MvPolynomial I F ⧸ U} (ha : a ≠ 0) :
    ∃ (y : J → F) (v : (MvPolynomial I F ⧸ U) →ₐ[F] F),
      (∀ j, scalarHeight (y j) ≤ scalarHeight (2:F)) ∧
      v.toRingHom.comp g.toRingHom = eval y ∧ v a ≠ 0 := by
  let _ : Algebra (MvPolynomial J F) (MvPolynomial I F ⧸ U) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial J F) (MvPolynomial I F ⧸ U) :=
    algebraMap_isIntegral_iff.mp hint
  have hn := Ideal.under_ne_bot_of_integral_mem (R := MvPolynomial J F)
    (I := Ideal.span {a}) ha (Ideal.subset_span (Set.mem_singleton _))
    (Algebra.IsIntegral.isIntegral a)
  obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨y,hy,he⟩ := exists_small_eval_ne hpn
  obtain ⟨v,hv⟩ := lift_eval g hinj hint y
  refine ⟨y,v,hy,hv,fun h => he ?_⟩
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show g p ∈ Ideal.span {a} from hp)
  rw [← hv]
  change v (g p) = 0
  rw [hb,map_mul,h,zero_mul]

theorem affine_bounded (U : Ideal (MvPolynomial I F)) [U.IsPrime] :
    ∃ B : ℝ, ∀ p ∉ U, ∃ z : I → F, (∀ f ∈ U, eval z f = 0) ∧ eval z p ≠ 0 ∧
      absHeight z ≤ B := by
  classical
  let _ := Fintype.ofFinite I
  let R := MvPolynomial I F ⧸ U
  obtain ⟨s,g,hinj,hint⟩ := exists_integral_inj_algHom_of_fg F R
  let t := Ideal.Quotient.mkₐ F U
  choose C hC using fun i : I => integral_height_bound g.toRingHom
    (x := t (X i)) (hint (t (X i))) (scalarHeight (2:F))
  refine ⟨∑ i, C i,fun p hp => ?_⟩
  have htp : t p ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨y,v,hy,hv,hp'⟩ := small_lift g hinj hint htp
  let z := (v.comp t) ∘ X
  have he (f : MvPolynomial I F) : eval z f = v (t f) := by
    rw [← aeval_eq_eval]
    exact DFunLike.congr_fun (aeval_unique (v.comp t)).symm f
  refine ⟨z,fun f hf => ?_,by rw [he]; exact hp', (absHeight_le_sum z).trans ?_⟩
  · have htf : t f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    rw [he,htf,map_zero]
  · exact Finset.sum_le_sum fun i _ => hC i y v.toRingHom hy hv

end
end Bogomolov
