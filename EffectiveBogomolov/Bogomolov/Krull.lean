import Bogomolov.HilbertChain

/-! Equality of the dimension read from the Hilbert function with the
topological Krull dimension of the Zariski space of points. -/
namespace Bogomolov
open TopologicalSpace Order Set
open scoped ENat
noncomputable section

theorem height_from_steps {T : Type*} [PartialOrder T] (rank : T → ℕ)
    (hmono : StrictMono rank)
    (step : ∀ x, ∀ n < rank x, ∃ y, y < x ∧ n ≤ rank y) (x : T) :
    height x = rank x := by
  have wf : WellFounded (fun x y => rank x < rank y) := InvImage.wf rank wellFounded_lt
  induction x using wf.induction with
  | h x ih =>
    apply le_antisymm
    · rw [height_le_coe_iff]
      intro y hy
      rw [ih y (hmono hy)]
      exact_mod_cast hmono hy
    · cases he : rank x with
      | zero => simp
      | succ n =>
        obtain ⟨y,hy,hn⟩ := step x n (by omega)
        apply le_trans _ (height_add_one_le hy)
        rw [ih y (hmono hy)]
        exact_mod_cast Nat.succ_le_succ hn

variable {A I F : Type*} [Field F] {P : A → I → F}

theorem zariski_restrict (P : A → I → F) (S : Set A) :
    zariski (fun x : S => P x) = subZariski P S := by
  let _ := zariski P
  let _ := subZariski P S
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hu
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n,f,hf,he,h⟩ := hu x hx
    exact ⟨_,fun y hy => h y hy,(basic_open P hf).preimage continuous_subtypeVal,he⟩
  · intro h
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp h
    intro x hx
    obtain ⟨n,f,hf,he,h⟩ := hv x hx
    exact ⟨n,f,hf,he,fun y hy => h y hy⟩

theorem locus_restrict (P : A → I → F) (S : Set A) :
    locusIdeal (fun x : S => P x) univ = locusIdeal P S := by
  unfold locusIdeal
  apply congrArg Ideal.span
  ext f
  exact ⟨fun h => ⟨h.1,fun y => h.2 ⟨y,mem_univ y⟩⟩,fun h => ⟨h.1,fun y => h.2 y.val⟩⟩

variable [Finite I] [IsAlgClosed F]

theorem hilbert_krull_univ (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) univ) :
    @topologicalKrullDim A (zariski P) = dimension P univ := by
  let _ := zariski P
  let top : IrreducibleCloseds A := ⟨univ,hi,isClosed_univ⟩
  let rank := fun Z : IrreducibleCloseds A => dimension P Z
  have hm : StrictMono rank := fun Z W h =>
    dimension_strict P hn Z.isIrreducible.1 Z.isClosed W.isIrreducible h
  have step (Z : IrreducibleCloseds A) (n : ℕ) (h : n < rank Z) :
      ∃ Y, Y < Z ∧ n ≤ rank Y := by
    obtain ⟨Y,hy,hyc,hyi,hle⟩ := hyperplane_step hc hn Z.isIrreducible Z.isClosed h
    exact ⟨⟨Y,hyi,hyc⟩,hy,hle⟩
  have hh := height_from_steps rank hm step top
  have : krullDim (IrreducibleCloseds A) = (height top : WithBot ℕ∞) := by
    refine le_antisymm ?_ (height_le_krullDim _)
    rw [krullDim_eq_iSup_height]
    exact iSup_le fun Z => WithBot.coe_le_coe.mpr
      (height_mono (show Z ≤ top from Set.subset_univ _))
  rw [topologicalKrullDim,this,hh]
  rfl

theorem hilbert_krull (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    {S : Set A} (hS : @IsClosed _ (zariski P) S)
    (hi : @IsIrreducible _ (zariski P) S) :
    @topologicalKrullDim S (subZariski P S) = dimension P S := by
  let _ := zariski P
  have : IrreducibleSpace S := Subtype.irreducibleSpace hi
  have hi' : @IsIrreducible _ (zariski (fun x : S => P x)) univ := by
    rw [zariski_restrict]
    exact IrreducibleSpace.isIrreducible_univ S
  have h := hilbert_krull_univ (closed_locus hc hS) (fun x => hn x) hi'
  rw [zariski_restrict,dimension,locus_restrict] at h
  exact h

end
end Bogomolov
