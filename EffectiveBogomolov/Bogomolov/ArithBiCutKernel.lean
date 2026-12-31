import Bogomolov.ArithBiSaturation
import Bogomolov.ArithRestrictionRank

/-! Clearing a fixed auxiliary degree on the bihomogeneous section
ring suffices to compute all high ranks after restriction. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {X Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}
    {d : Grid} {f : MvPolynomial (I ⊕ J) F} {u : X → Y} {s : Y → F}

theorem biMap_zero (h : f ∈ biIdeal P Q) : biMap P Q f = 0 := by
  have h₀ : biIdeal P Q ≤ RingHom.ker (biMap P Q).toRingHom :=
    Ideal.span_le.mpr fun _ hp => RingHom.mem_ker.mpr hp.2
  exact RingHom.mem_ker.mp (h₀ h)

theorem biMap_mem (P : Y → I → F) (Q : Y → J → F) (h : f ∈ biPiece I J F d) :
    biMap P Q f ∈ biSeries P Q d := by
  unfold biSeries
  rw [← biMap_range]
  exact ⟨⟨f,h⟩,rfl⟩

theorem biMap_lift (h : s ∈ biSeries P Q d) :
    ∃ f ∈ biPiece I J F d, biMap P Q f = s := by
  unfold biSeries at h
  rw [← biMap_range] at h
  obtain ⟨f,hf⟩ := h
  exact ⟨f,f.prop,hf⟩

theorem biMap_pull (P : Y → I → F) (Q : Y → J → F) (u : X → Y)
    (f : MvPolynomial (I ⊕ J) F) :
    biMap (P ∘ u) (Q ∘ u) f = (biMap P Q f) ∘ u := by
  have h : biMap (P ∘ u) (Q ∘ u) = (arith_pull u).comp (biMap P Q) := by
    ext i x
    cases i <;> simp [biMap] <;> rfl
  rw [h]
  rfl

theorem bi_saturation_of_division (hf : f ∈ biPiece I J F d)
    (he : biMap P Q f = s) (ht : s ∘ u = 0)
    (h : ∀ k, ∀ z ∈ biSeries P Q k, z ∘ u = 0 →
      ∃ g n : Grid, g+k = n+d ∧ ∀ b ∈ biSeries P Q g, ∃ a ∈ biSeries P Q n, b*z = a*s) :
    BiSaturation (biIdeal P Q ⊔ Ideal.span {f}) (biIdeal (P ∘ u) (Q ∘ u)) := by
  refine ⟨sup_le ?_ ?_,?_⟩
  · apply Ideal.span_le.mpr
    rintro p ⟨hp,hp'⟩
    exact Ideal.subset_span ⟨hp,by rw [biMap_pull,hp'];rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ rfl
    exact Ideal.subset_span ⟨⟨d,hf⟩,by rw [biMap_pull,he,ht]⟩
  · intro p hp k hk
    have ht' := biMap_zero hp
    rw [biMap_pull] at ht'
    obtain ⟨g,n,hg,hdiv⟩ := h _ _ (biMap_mem P Q hk) ht'
    refine ⟨g,fun q hq => ?_⟩
    obtain ⟨a,ha,he'⟩ := hdiv _ (biMap_mem P Q hq)
    obtain ⟨r,hr,rfl⟩ := biMap_lift ha
    have h₁ : q*p-r*f ∈ biPiece I J F (g+k) := by
      apply Submodule.sub_mem
      · rw [biPiece_mul]
        exact Submodule.mul_mem_mul hq hk
      · rw [hg,biPiece_mul]
        exact Submodule.mul_mem_mul hr hf
    have h₂ : q*p-r*f ∈ biIdeal P Q :=
      Ideal.subset_span ⟨⟨_,h₁⟩,by rw [map_sub,map_mul,map_mul,he,he',sub_self]⟩
    exact Submodule.mem_sup.mpr ⟨_,h₂,r*f,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
      sub_add_cancel _ _⟩

variable [Fintype I] [Fintype J]

theorem bi_cut_colon (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hf : f ∈ biPiece I J F d) (hn : biMap P Q f ≠ 0) (k : Grid) :
    biHilbert ((biIdeal P Q).colon {f}) k = biHilbert (biIdeal P Q) k := by
  have he : biKernel ((biIdeal P Q).colon {f}) k = biKernel (biIdeal P Q) k := by
    apply le_antisymm
    · intro z hz
      refine ⟨hz.1,Ideal.subset_span ⟨⟨k,hz.1⟩,?_⟩⟩
      by_contra h
      have h₁ : z*f ∈ biIdeal P Q := Submodule.mem_colon_singleton.mp hz.2
      have h₂ := biMap_zero h₁
      rw [map_mul] at h₂
      exact biSeries_regular hp hq hi (biMap_mem P Q hz.1) (biMap_mem P Q hf) h hn h₂
    · exact fun _ h => ⟨h.1,Submodule.mem_colon_singleton.mpr ((biIdeal P Q).mul_mem_right f h.2)⟩
  rw [biHilbert,biHilbert,he]

theorem bi_cut_rank (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hs : s ∈ biSeries P Q d) (hn : s ≠ 0) (ht : s ∘ u = 0)
    (h : ∀ k, ∀ z ∈ biSeries P Q k, z ∘ u = 0 →
      ∃ g n : Grid, g+k = n+d ∧ ∀ b ∈ biSeries P Q g, ∃ a ∈ biSeries P Q n, b*z = a*s) :
    ∀ᶠ k in atTop, biRank P Q (k+d) = biRank P Q k + biRank (P ∘ u) (Q ∘ u) (k+d) := by
  obtain ⟨f,hf,he⟩ := biMap_lift hs
  have hne : biMap P Q f ≠ 0 := he.symm ▸ hn
  have hn' : f ≠ 0 := by rintro rfl;exact hne (map_zero _)
  have hh : BiHomogeneous (Ideal.span {f}) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
  have heq := (bi_saturation_of_division hf he ht h).hilbert
    ((biIdeal_homogeneous P Q).sup hh) (biIdeal_homogeneous _ _)
  rw [← biHilbert_rank,← biHilbert_rank]
  filter_upwards [(grid_shift d).eventually heq] with k hk
  rw [bi_hilbert_cut (biIdeal_homogeneous _ _) hf hn' k,bi_cut_colon hp hq hi hf hne,hk]

end
end Bogomolov
