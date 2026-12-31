import Bogomolov.ArithHorizontalVolume
import Bogomolov.SignedBase

/-! Upper bound for the horizontal contribution to the arithmetic
index on a complete intersection curve in the signed model. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

def sectionCost (k : ℕ) (H r E D K : ℝ) :=
  if k = 0 then 4*H else 12*(H+r*E/D*K)

variable {A I F : Type*} [Field F] [Fintype I] [AddCommGroup A] [IsAlgClosed F]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    (hp : ∀ x, P x ≠ 0) (hc : projectivelyClosed P) (hr : SignedRegular P)
    {M N : SectionFamily A F} {C C' : ℝ}
    (ha : M.RegularOn P) (hb : N.RegularOn P)
    (hM : M.Parallelogram C) (hN : N.Parallelogram C')
    {σ : Bool} {a b p q l k m m' : ℕ} {c c' H K : ℝ}
    {S T : Set A} {U : Set (A × A)} {D : Set S}

include hc hr ha hb hM hN in
theorem signed_horizontal (h₁ : 0 < p) (h₂ : 0 < l)
    (hf : SparseFlag P S T k m c) (hl : SparseFlag (signedBase P N σ b l) (T ×ˢ T) U 1 m' c')
    (hd : dimension P S = 1+k) (hdense : @Dense S (subZariski P S) D)
    (hdh : ∀ x ∈ D, (horizontalFamily (sectionFamily P hp) M N a b (p+q+l)).height x ≤ H ∧
      absHeight (P x) ≤ K) :
    let Q := sectionFamily P hp
    let W := horizontalFamily Q M N a b (p+q+l)
    (signedFamily Q M σ a p + splitFamily Q M a q).volume U ≤
      m' * (m:ℝ)^2 * (W.trace P S:ℝ)^2 *
        (sectionCost k H (↑(1+k:ℕ)) (W.trace P S) (projectiveDegree P S) (K+c) +
          2*(a*C+b*C'+c')) := by
  intro Q W
  let L := signedBase P N σ b l
  have hL : ∀ x, L x ≠ 0 := signedBase_ne σ b l hp
  have hL' : projectivelyClosed L := signedBase_closed σ b l hp hb hr hc h₂
  obtain ⟨e,he⟩ := signedBase_inverse (N := N) σ b l hp h₂
  obtain ⟨f,hf'⟩ := signedBase_regular σ b l hb hr
  have hA := (signedFamily_regular hp σ a p ha hr).compose he
  have hB := (splitFamily_regular hp a q ha).compose he
  have hR := (signedFamily_recovers (M := M) hp σ a p h₁).compose hf'
  have haW : W.RegularOn P :=
    ((ha.smul (3*a)).add (hb.smul (2*b))).add ((sectionFamily_self hp).smul _)
  have hW : W.Recovers P := by
    unfold W horizontalFamily
    rw [add_comm]
    exact ((sectionFamily_recovers hp).smul (by omega)).add _
  have hs := (haW.split hp).compose he
  have hs' := hW.split.compose hf'
  have hz := (reverseFamily_regular σ a b ha hb hr).compose he
  have hproj : BoundedProjection
      (signedFamily Q M σ a p + splitFamily Q M a q + sectionFamily L hL +
        reverseFamily M N σ a b).coords W.split.coords (a*C+b*C') := by
    rw [signedBase_family σ b l hp hL]
    exact signed_comparison Q σ a b p q l hM hN
  by_cases hk : k = 0
  · subst k
    cases hf with
    | nil hi =>
      have ht := hl.curve_square_volume hA hB hR hL hL' hs hs' hz hproj haW hW hp hi hd
        hdense (H := H) (fun x hx => (hdh x hx).1)
      rw [sectionCost,ite_eq_left rfl,Nat.cast_one,one_pow,mul_one]
      exact ht
  · rw [sectionCost,ite_eq_right hk]
    exact hf.horizontal_volume hl hA hB hR hL hL' hs hs' hz hproj haW hW hp hc hd hdense hdh

end
end Bogomolov

