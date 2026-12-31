import Bogomolov.BidegreeHeight
import Bogomolov.NegativePositive

/-! A multiplier over the function field gives actual cross-product
identities on the entire projective image. -/
namespace Bogomolov
open Set Filter Module
noncomputable section
variable {Y I J F L : Type*} [Field F] [Field L] [Algebra F L]
    {P : Y → I → F} {Q : Y → J → F} (e : (Y → F) →ₐ[F] L)

def BiFaithful (P : Y → I → F) (Q : Y → J → F) : Prop :=
  ∀ k, ∀ z ∈ biSeries P Q k, z ≠ 0 → e z ≠ 0

theorem map_biSeries (P : Y → I → F) (Q : Y → J → F) (k : Grid) :
    (biSeries P Q k).map e.toLinearMap =
      biSpace ((linearSeries P).map e.toLinearMap) ((linearSeries Q).map e.toLinearMap) k :=
  arith_biSpace_map _ _ _ _

variable {e}

theorem BiFaithful.nonzero [Nonempty Y] (he : BiFaithful e P Q)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (k : Grid) :
    ∃ f ∈ biSeries P Q k, e f ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨f,hf,hf'⟩ := biSeries_at hp hq k x
  exact ⟨f,hf,he _ _ hf (Function.ne_iff.mpr ⟨x,hf'⟩)⟩

theorem BiFaithful.left [Nonempty Y] (he : BiFaithful e P Q)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) :
    (linearSeries P).map e.toLinearMap ≠ ⊥ := by
  obtain ⟨f,hf,hn⟩ := he.nonzero hp hq (1,0)
  simp only [biSeries,pow_zero,pow_one,mul_one] at hf
  exact ((linearSeries P).map e.toLinearMap).ne_bot_iff.mpr ⟨_,⟨f,hf,rfl⟩,hn⟩

theorem BiFaithful.right [Nonempty Y] (he : BiFaithful e P Q)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) :
    (linearSeries Q).map e.toLinearMap ≠ ⊥ := by
  obtain ⟨f,hf,hn⟩ := he.nonzero hp hq (0,1)
  simp only [biSeries,pow_zero,pow_one,one_mul] at hf
  exact ((linearSeries Q).map e.toLinearMap).ne_bot_iff.mpr ⟨_,⟨f,hf,rfl⟩,hn⟩

theorem BiFaithful.cross [Nonempty Y] (he : BiFaithful e P Q)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) {a b : Grid} {u : L} (hu : u ≠ 0)
    (ht : ∀ w ∈ biSpace ((linearSeries P).map e.toLinearMap) ((linearSeries Q).map e.toLinearMap) b,
      u*w ∈ biSpace ((linearSeries P).map e.toLinearMap) ((linearSeries Q).map e.toLinearMap) a) :
    BiWitness P Q a b := by
  have hsec (z) (hz : z ∈ biSeries P Q b) : ∃ w ∈ biSeries P Q a, e w = u * e z := by
    rw [← map_biSeries e P Q b,← map_biSeries e P Q a] at ht
    exact ht _ ⟨z,hz,rfl⟩
  obtain ⟨g,hg,hg'⟩ := he.nonzero hp hq b
  obtain ⟨f,hf,hf'⟩ := hsec g hg
  have hf₀ : f ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hf'
    exact mul_ne_zero hu hg' hf'.symm
  refine ⟨f,hf,hf₀,g,hg,fun hz => hg' (hz ▸ map_zero e),fun z hz => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hsec z hz
  refine ⟨w,hw,sub_eq_zero.mp ?_⟩
  by_contra hne
  have hmem : f*z-g*w ∈ biSeries P Q (a+b) := by
    rw [biSeries_add,mul_comm g w]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul hf hz) (Submodule.mul_mem_mul hw hg)
  apply he _ _ hmem hne
  rw [map_sub,map_mul,map_mul,hf',hw']
  ring

variable [Fintype I] [Fintype J] [Infinite F]
    {r : ℕ} {d : ℤ}

theorem projective_multiplier (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (h : UpperPencil (biRank P Q) (r+1) d) (hd : d ≤ mixedLead (biRank P Q) (r+1) 0) :
    ∀ᶠ s : ℕ in atTop, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      BiWitness P Q ((k+1)*n+s,s) (s,k*n) := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace Y := ⟨hi.2⟩
  have : IrreducibleSpace Y := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  obtain ⟨M,hmax,hM⟩ := Ideal.exists_le_maximal _ (vanishOpenIdeal_proper Y F)
  let _ := Ideal.Quotient.field M
  let e := Ideal.Quotient.mkₐ F M
  have he : BiFaithful e P Q :=
    fun _ _ hz hn => vanishOpenIdeal_regular hM (biSeries_open hp hq hz) hn
  have hU := (Module.Finite.iff_fg.mp (linearSeries_finite P)).map e.toLinearMap
  have hV := (Module.Finite.iff_fg.mp (linearSeries_finite Q)).map e.toLinearMap
  rw [biRank_in_field hp hq hi M hM] at h hd
  filter_upwards [series_multiplier hU hV (he.left hp hq) (he.right hp hq) h hd] with s hs
  intro k
  filter_upwards [hs k] with n hn
  obtain ⟨u,hu,hm⟩ := hn
  exact he.cross hp hq hu hm

end
end Bogomolov

