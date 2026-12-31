import Bogomolov.ArithCut
import Bogomolov.ArithCurveFamily

/-! Integral flags of hypersurface cuts. Their dimensions and degrees
are computed on homogeneous coordinate rings, allowing saturation. -/
namespace Bogomolov
open MvPolynomial Set
noncomputable section
variable {A I F : Type*} [Field F] (P : A → I → F)

/-- A flag of k integral cuts of product of degrees m, from S to T.
Only equations and their saturated ideals are used. -/
inductive ProjectiveFlag : Set A → Set A → ℕ → ℕ → Prop
  | nil {S : Set A} (hi : @IsIrreducible A (zariski P) S) : ProjectiveFlag S S 0 1
  | cut {S T U : Set A} {k m d : ℕ} {f : MvPolynomial I F} {x : A}
      (hi : @IsIrreducible A (zariski P) S) (htu : T ⊆ S)
      (hd : 0 < d) (hf : f.IsHomogeneous d)
      (hx : x ∈ S) (he : eval (P x) f ≠ 0)
      (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T))
      (tail : ProjectiveFlag T U k m) : ProjectiveFlag S U (k+1) (m*d)

variable {P} {S T : Set A} {k m : ℕ}

theorem ProjectiveFlag.integral (h : ProjectiveFlag P S T k m) :
    @IsIrreducible A (zariski P) T := by
  induction h with
  | nil hi => exact hi
  | cut _ _ _ _ _ _ _ _ ih => exact ih

theorem ProjectiveFlag.subset (h : ProjectiveFlag P S T k m) : T ⊆ S := by
  induction h with
  | nil _ => exact Subset.rfl
  | cut _ ht _ _ _ _ _ _ ih => exact ih.trans ht

theorem ProjectiveFlag.pos (h : ProjectiveFlag P S T k m) : 0 < m := by
  induction h with
  | nil _ => exact Nat.one_pos
  | cut _ _ hd _ _ _ _ _ ih => exact Nat.mul_pos ih hd

variable [Finite I]

theorem ProjectiveFlag.degree (h : ProjectiveFlag P S T k m) (hp : ∀ x, P x ≠ 0)
    {r : ℕ} (hr : dimension P S = r+k) :
    dimension P T = r ∧ projectiveDegree P T = m * projectiveDegree P S := by
  induction h with
  | nil _ => exact ⟨hr,by simp⟩
  | @cut S U T k m d f x hi _ hd hf hx he hs _ ih =>
    obtain ⟨hu,hD⟩ := arith_hypersurface_degree hp hi
      (show dimension P S = (r+k)+1 from hr) hd hf hx he hs
    obtain ⟨h₁,h₂⟩ := ih hu
    exact ⟨h₁,by rw [h₂,hD,Nat.cast_mul,mul_assoc]⟩

theorem ProjectiveFlag.curve (h : ProjectiveFlag P S T k m) (hp : ∀ x, P x ≠ 0)
    (hr : dimension P S = 1+k) :
    CurveSeries (fun x : T => P x) ∧
      projectiveDegree (fun x : T => P x) univ = m * projectiveDegree P S := by
  obtain ⟨hd,hD⟩ := h.degree hp hr
  refine ⟨⟨arith_restrict_integral h.integral,?_⟩,?_⟩
  · rw [dimension,arith_restrict_hilbert];exact hd
  · rw [projectiveDegree,arith_restrict_hilbert];exact hD

end
end Bogomolov
