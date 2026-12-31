import Bogomolov.GeoTanSparseFlag
import Bogomolov.ArithSignedDegree

/-! Low-cost integral cuts in the orbit embeddings and the signed
square embeddings, with closedness in the original coordinates. -/
namespace Bogomolov
open Set
noncomputable section
variable {A I F : Type*} [Field F] {P : A → I → F} {S T : Set A}

theorem geo_segre_closed (hn : ∀ x, P x ≠ 0) (hs : @IsClosed _ (zariski P) S) :
    @IsClosed _ (zariski (segreSquare P)) (S ×ˢ S) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  exact (hs.preimage (segre_fst hn)).inter (hs.preimage (segre_snd hn))

theorem geo_segre_integral (hi : @IsIrreducible _ (zariski P) S) :
    @IsIrreducible _ (zariski (segreSquare P)) (S ×ˢ S) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  have he : S ×ˢ S = image2 Prod.mk S S :=
    Set.ext fun z => ⟨fun h => ⟨z.1,h.1,z.2,h.2,rfl⟩,by rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨hx,hy⟩⟩
  rw [he]
  exact irreducible_image₂ _ (segre_slice_first P) (segre_slice_second P) hi hi

variable [Fintype I] [AddCommGroup A] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (H : PolarizedModel P) {ε : ℝ} {r : ℕ}

include H in
theorem geo_sparse_orbit (hi : @IsIrreducible _ (zariski P) S)
    (hs : @IsClosed _ (zariski P) S) (hd : dimension P S = 1+r)
    (k : ℕ) (hε : 0 < ε) :
    ∃ (T : Set A) (m : ℕ) (c : ℝ), @IsClosed _ (zariski P) T ∧
      @IsIrreducible _ (zariski P) T ∧ dimension P T = 1 ∧
      SparseFlag (orbitPair P k) S T r m c ∧ c < ε := by
  have hi' : @IsIrreducible _ (zariski (orbitPair P k)) S := by rwa [H.orbitPair_topology]
  have hs' : @IsClosed _ (zariski (orbitPair P k)) S := by rwa [H.orbitPair_topology]
  obtain ⟨T,m,c,ht,hit,hdt,hf,hc⟩ := geo_sparse_flag (H.orbitPair_closed k)
    (orbitPair_nonzero H.nonzero k) hi' hs' (r := 1) (by decide)
    ((H.orbitPair_degree hi.1 k).1.trans hd) hε
  rw [H.orbitPair_topology] at ht hit
  exact ⟨T,m,c,ht,hit,(H.orbitPair_degree hit.1 k).1.symm.trans hdt,hf,hc⟩

variable [DecidableEq I] (v : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ)

theorem geo_square_topology :
    zariski (squareBase H v W σ k) = zariski (segreSquare P) := by
  obtain ⟨_,h₁⟩ := signedBase_inverse (N := H.orbitEnd k v.val) σ W.b W.l
    (orbitPair_nonzero H.nonzero k) W.hl
  obtain ⟨_,h₂⟩ := signedBase_regular σ W.b W.l (endFamily_regular H v k)
    (H.orbitPair_signedRegular k)
  have h₃ := (H.orbitPair_inverse k).square (orbitPair_nonzero H.nonzero k)
  have h₄ := (H.orbitPair_regular k).square H.nonzero
  exact le_antisymm (continuous_id_iff_le.mp (h₁.trans h₃).continuous)
    (continuous_id_iff_le.mp (h₄.trans h₂).continuous)

theorem geo_square_dimension {U : Set (A × A)}
    (hi : @IsIrreducible _ (zariski (segreSquare P)) U) :
    dimension (squareBase H v W σ k) U = dimension (segreSquare P) U := by
  obtain ⟨_,h₁⟩ := signedBase_inverse (N := H.orbitEnd k v.val) σ W.b W.l
    (orbitPair_nonzero H.nonzero k) W.hl
  obtain ⟨_,h₂⟩ := signedBase_regular σ W.b W.l (endFamily_regular H v k)
    (H.orbitPair_signedRegular k)
  have h₃ := (H.orbitPair_inverse k).square (orbitPair_nonzero H.nonzero k)
  have h₄ := (H.orbitPair_regular k).square H.nonzero
  have hp : ∀ x, segreSquare P x ≠ 0 := fun x => outerVector_ne (H.nonzero x.1) (H.nonzero x.2)
  have hL := squareBase_nonzero H v W σ k
  have hA := sectionFamily_regular hL (h₄.trans h₂)
  have hB := (sectionFamily_recovers hL).compose (h₁.trans h₃)
  have h := hB.dimension hA hp hi
  rw [sectionSet_dimension (sectionFamily _ hL).sectionSet_coords] at h
  exact h

theorem geo_sparse_square (hi : @IsIrreducible _ (zariski P) T)
    (ht : @IsClosed _ (zariski P) T) (hd : dimension P T = 1) (hε : 0 < ε) :
    ∃ (U : Set (A × A)) (m : ℕ) (c : ℝ), @IsClosed _ (zariski (segreSquare P)) U ∧
      @IsIrreducible _ (zariski (segreSquare P)) U ∧
      dimension (segreSquare P) U = 1 ∧
      SparseFlag (squareBase H v W σ k) (T ×ˢ T) U 1 m c ∧ c < ε := by
  have hi' : @IsIrreducible _ (zariski (squareBase H v W σ k)) (T ×ˢ T) := by
    rw [geo_square_topology]; exact geo_segre_integral hi
  have ht' : @IsClosed _ (zariski (squareBase H v W σ k)) (T ×ˢ T) := by
    rw [geo_square_topology]; exact geo_segre_closed H.nonzero ht
  have h₂ := signed_surface_dim (orbitPair_nonzero H.nonzero k) (endFamily_regular H v k)
    (H.orbitPair_signedRegular k) W.hl (T := T) (by rwa [H.orbitPair_topology])
    ((H.orbitPair_degree hi.1 k).1.trans hd) (σ := σ) (b := W.b) hi'
  obtain ⟨U,m,c,hu,hiu,hdu,hf,hc⟩ := geo_sparse_flag (squareBase_closed H v W σ k)
    (squareBase_nonzero H v W σ k) hi' ht' (r := 1) (k := 1) (by decide) h₂ hε
  rw [geo_square_topology] at hu hiu
  exact ⟨U,m,c,hu,hiu,(geo_square_dimension H v W σ k hiu).symm.trans hdu,hf,hc⟩

end
end Bogomolov