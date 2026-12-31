import Bogomolov.GeometricIndex
import Bogomolov.AdditionGeometry
import Mathlib.Topology.NoetherianSpace
import Mathlib.Tactic.Linarith

/-! An exact quadratic form bounded above on one nonempty
projective open subset is nonpositive everywhere. -/
namespace Bogomolov
open Set TopologicalSpace
noncomputable section
variable {I A F : Type*} [Field F] [Fintype I] {P : A → I → F}

theorem model_noetherian (P : A → I → F) :
    let _ := zariski P
    NoetherianSpace A := by
  let _ := zariski P
  let J : Opens A → Ideal (MvPolynomial I F) := fun U => locusIdeal P (U : Set A)ᶜ
  have h : StrictMono J := by
    intro U V huv
    have he : (V : Set A)ᶜ ⊂ (U : Set A)ᶜ :=
      ⟨fun _ hx hu => hx (huv.le hu),fun hl => huv.not_ge
        (fun _ hx => by by_contra h;exact hl h hx)⟩
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset he
    obtain ⟨_,f,_,hf,hn⟩ := separate_form P V.isOpen.isClosed_compl hx'
    exact lt_of_le_not_ge (locus_antitone P he.1) fun h => hn (locus_eval P (h hf) hx)
  exact Subrelation.wf (fun h' => h h') (InvImage.wf J wellFounded_gt)

variable [AddCommGroup A]

theorem PolarizedModel.translate_cover (H : PolarizedModel P) {U : Set A}
    (ho : @IsOpen A (zariski P) U) (hu : U.Nonempty) :
    ∃ S : Finset A, ∀ x, ∃ y ∈ S, x+y ∈ U ∧ x-y ∈ U := by
  let _ := zariski P
  have : NoetherianSpace A := model_noetherian P
  have : PreirreducibleSpace A := ⟨H.integral.2⟩
  let V (y : A) := {x : A | x+y ∈ U ∧ x-y ∈ U}
  have hv (y : A) : IsOpen (V y) :=
    (ho.preimage (H.translate y)).inter (ho.preimage
      (show Continuous (fun x => x-y) by simp_rw [sub_eq_add_neg];exact H.translate (-y)))
  have hcov : univ ⊆ ⋃ y, V y := by
    rintro x -
    obtain ⟨z,hz⟩ := hu
    have ha : Continuous (fun y => x+y) := by simp_rw [add_comm x];exact H.translate x
    have hb : Continuous (fun y => x-y) := by
      let _ := zariski (segreSquare P)
      exact (segre_snd H.nonzero).comp (H.sum_diff.comp (segre_slice_first P x))
    obtain ⟨y,hy,hy'⟩ := nonempty_preirreducible_inter (ho.preimage ha) (ho.preimage hb)
      ⟨z-x,by change x+(z-x) ∈ U; rwa [show x+(z-x) = z by abel]⟩
      ⟨x-z,by simpa only [Set.mem_preimage,sub_sub_cancel] using hz⟩
    exact mem_iUnion.mpr ⟨y,hy,hy'⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V hv hcov
  refine ⟨S,fun x => ?_⟩
  obtain ⟨y,hy,hyt⟩ := mem_iUnion₂.mp (hS (mem_univ x))
  exact ⟨y,hy,hyt⟩

theorem PolarizedModel.quadratic_nonpos (H : PolarizedModel P) {U : Set A}
    (ho : @IsOpen A (zariski P) U) (hu : U.Nonempty) (q : A → ℝ)
    (hp : ∀ x y, q (x+y) + q (x-y) = 2*(q x+q y))
    (hs : ∀ x (n : ℕ), q (n • x) = (n:ℝ)^2*q x)
    (C : ℝ) (hC : ∀ x ∈ U, q x ≤ C) (x : A) : q x ≤ 0 := by
  obtain ⟨S,hS⟩ := H.translate_cover ho hu
  obtain ⟨B,hB⟩ := (S.finite_toSet.image (fun y => C-q y)).bddAbove
  have hm (n : ℕ) : (n:ℝ)^2*q x ≤ B := by
    obtain ⟨y,hy,h₁,h₂⟩ := hS (n • x)
    have h : C-q y ≤ B := hB (mem_image_of_mem (fun y => C-q y) hy)
    linarith [hp (n • x) y,hC _ h₁,hC _ h₂,hs x n]
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_nat_gt (B / q x)
  have he := (div_lt_iff₀ hx).mp hn
  have hn' : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  exact (hm n).not_gt (he.trans_le (mul_le_mul_of_nonneg_right hn' hx.le))

end
end Bogomolov

