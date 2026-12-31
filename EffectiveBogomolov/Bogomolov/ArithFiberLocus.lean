import Bogomolov.ArithActionFiber
import Bogomolov.MetricFiberImage

/-! On a fixed geometric fibre every compatible change of
representatives sends the arithmetic locus to a closure with the
same Hilbert function and the same irreducibility and properness. -/
namespace Bogomolov
open Set NumberField MvPolynomial
noncomputable section

variable {A B I F : Type*} [Field F] {P : A → I → F} {Q : B → I → ℂ}
    {τ : F →+* ℂ} {f : A → B} {S : Set A}

def arithFiber (Q : B → I → ℂ) (f : A → B) (S : Set A) :=
  @closure _ (zariski Q) (f '' S)

variable (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q (f x) = c • (τ ∘ P x))

theorem arithFiber_closed (Q : B → I → ℂ) (f : A → B) (S : Set A) :
    @IsClosed B (zariski Q) (arithFiber Q f S) := by
  let _ := zariski Q
  exact isClosed_closure

include h

theorem arithFiber_iff [Fintype I] (x : B) (hq : ∀ x, Q x ≠ 0) :
    x ∈ arithFiber Q f S ↔ Q x ∈ metricCone (fun y : S => τ ∘ P y) := by
  rw [arithFiber,geo_scalar_closure h,metricCone_extension (P := fun y : S => P y),
    and_iff_right (hq x)]

theorem arithFiber_preimage (hs : @IsClosed A (zariski P) S) :
    f ⁻¹' arithFiber Q f S = S := by
  let _ := zariski Q
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨d,p,hp,hm,he⟩ := separate_form P hs hn
    have hz := (geo_scalar_closure h (f x) S).mp hx p
      ⟨⟨d,hp⟩,fun y => locus_eval P hm y.prop⟩
    obtain ⟨c,hc,hx'⟩ := h x
    rw [hx',(hp.map _).eval_smul,← MvPolynomial.map_eval,
      mul_eq_zero,or_iff_right (pow_ne_zero _ hc),map_eq_zero] at hz
    exact he hz
  · exact fun hx => subset_closure (mem_image_of_mem _ hx)

theorem arithFiber_image (S : Set A) (hq : ∀ x, Q x ≠ 0) :
    MetricFiberImage (arith_slice P S) τ Q (arithFiber Q f S) := by
  apply metricFiberImage_closure (f ∘ (Subtype.val : S → A)) (fun x => h x) hq
  rw [range_comp,Subtype.range_coe]
  rfl

theorem arithFiber_continuous :
    @Continuous A B (zariski P) (zariski Q) f := by
  let _ := τ.toAlgebra
  exact @Continuous.comp _ _ _ (zariski P) (zariski (fun x => τ ∘ P x)) (zariski Q)
    id f (geo_reparam_continuous h) (geo_scalar_continuous (L := ℂ) P)

theorem arithFiber_integral (hi : @IsIrreducible A (zariski P) S) :
    @IsIrreducible B (zariski Q) (arithFiber Q f S) := by
  let _ := zariski P
  let _ := zariski Q
  exact (hi.image _ (arithFiber_continuous h).continuousOn).closure

theorem arithFiber_proper (hs : IntegralProper P S) :
    IntegralProper Q (arithFiber Q f S) := by
  refine ⟨arithFiber_closed _ _ _,arithFiber_integral h hs.integral,?_⟩
  intro hz
  exact hs.proper ((arithFiber_preimage h hs.closed).symm.trans (by rw [hz,preimage_univ]))

variable [Fintype I]

theorem arithFiber_hilbert (S : Set A) :
    hilbert (locusIdeal Q (arithFiber Q f S)) = hilbert (locusIdeal P S) := by
  rw [arithFiber,geo_locus_closure,geo_reparam_locus h]
  exact geo_scalar_hilbert τ P S

theorem arithFiber_dimension (S : Set A) :
    dimension Q (arithFiber Q f S) = dimension P S := congrArg dimOf (arithFiber_hilbert h S)

theorem arithFiber_degree (S : Set A) :
    projectiveDegree Q (arithFiber Q f S) = projectiveDegree P S :=
  congrArg degreeOf (arithFiber_hilbert h S)

end
end Bogomolov
