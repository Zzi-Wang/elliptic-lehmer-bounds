import Bogomolov.ArithBiRank
import Bogomolov.ArithGridRays

/-! Monotonicity of the two-parameter Hilbert function on an
irreducible Segre image, and equality of dimensions on positive rays. -/
namespace Bogomolov
open Module Filter Set
noncomputable section

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

def biSeries (P : Y → I → F) (Q : Y → J → F) (k : Grid) :=
  (linearSeries P)^k.1 * (linearSeries Q)^k.2

theorem biSeries_add (P : Y → I → F) (Q : Y → J → F) (k l : Grid) :
    biSeries P Q (k+l) = biSeries P Q k * biSeries P Q l := by
  simp only [biSeries,Prod.fst_add,Prod.snd_add,pow_add]
  ac_rfl

theorem biSeries_diagonal (P : Y → I → F) (Q : Y → J → F) (n : ℕ) :
    biSeries P Q (n,n) = linearSeries (seriesPower (diagonalSeries P Q) n) := by
  rw [linearSeries_pow,linearSeries_diagonal,mul_pow]
  rfl

theorem biSeries_at (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (k : Grid) (x : Y) :
    ∃ s ∈ biSeries P Q k, s x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hq x)
  refine ⟨_,Submodule.mul_mem_mul ((linearSeries P).pow_mem_pow (coordinate_section _ i) k.1)
    ((linearSeries Q).pow_mem_pow (coordinate_section _ j) k.2),?_⟩
  rw [Pi.mul_apply,Pi.pow_apply,Pi.pow_apply]
  exact mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ hj)

variable [Fintype I] [Fintype J]

theorem biSeries_finite (P : Y → I → F) (Q : Y → J → F) (k : Grid) :
    Module.Finite F (biSeries P Q k) :=
  Module.Finite.iff_fg.mpr
    (((Module.Finite.iff_fg.mp (linearSeries_finite P)).pow _).mul
      ((Module.Finite.iff_fg.mp (linearSeries_finite Q)).pow _))

theorem biSeries_open (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    {k : Grid} {s : Y → F} (hs : s ∈ biSeries P Q k) :
    @IsOpen Y (zariski (diagonalSeries P Q)) {x | s x ≠ 0} := by
  let _ := zariski (diagonalSeries P Q)
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨t,ht,htx⟩ := biSeries_at hp hq k.swap x
  have he : k+k.swap = (k.1+k.2,k.1+k.2) := Prod.ext rfl (Nat.add_comm _ _)
  have hst : s*t ∈ biSeries P Q (k+k.swap) := by
    rw [biSeries_add]
    exact Submodule.mul_mem_mul hs ht
  rw [he,biSeries_diagonal] at hst
  exact ⟨{y | (s*t) y ≠ 0},fun _ hy => left_ne_zero_of_mul hy,
    seriesPower_open (P := diagonalSeries P Q) continuous_id hst,mul_ne_zero hx htx⟩

theorem biSeries_regular (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {k l : Grid} {s t : Y → F} (hs : s ∈ biSeries P Q k) (ht : t ∈ biSeries P Q l)
    (hs' : s ≠ 0) (ht' : t ≠ 0) : s*t ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hs'
  obtain ⟨y,hy⟩ := Function.ne_iff.mp ht'
  obtain ⟨z,_,hz,hz'⟩ := hi.2 _ _ (biSeries_open hp hq hs) (biSeries_open hp hq ht)
    ⟨x,mem_univ _,hx⟩ ⟨y,mem_univ _,hy⟩
  exact Function.ne_iff.mpr ⟨z,mul_ne_zero hz hz'⟩

theorem biRank_monotone (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) : Monotone (biRank P Q) := by
  intro k l he
  obtain ⟨x,_⟩ := hi.1
  obtain ⟨s,hs,hs'⟩ := biSeries_at hp hq (l-k) x
  have hsm (t : biSeries P Q k) : s*t.val ∈ biSeries P Q l := by
    have h : l-k+k = l := Prod.ext (Nat.sub_add_cancel he.1) (Nat.sub_add_cancel he.2)
    have h' : s*t.val ∈ biSeries P Q (l-k+k) := by
      rw [biSeries_add]
      exact Submodule.mul_mem_mul hs t.prop
    rwa [h] at h'
  let f := LinearMap.codRestrict (biSeries P Q l)
    ((LinearMap.mulLeft F s).domRestrict (biSeries P Q k)) hsm
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    apply Subtype.ext
    by_contra hn
    exact biSeries_regular hp hq hi hs t.prop (Function.ne_iff.mpr ⟨x,hs'⟩)
      hn (congrArg Subtype.val ht)
  have := biSeries_finite P Q l
  have h := LinearMap.finrank_le_finrank_of_injective hf
  exact Int.ofNat_le.mpr h


def scaledDiagonal (P : Y → I → F) (Q : Y → J → F) (a b : ℕ) :=
  diagonalSeries (seriesPower P a) (seriesPower Q b)

theorem biRank_on_ray (P : Y → I → F) (Q : Y → J → F) (a b : ℕ) :
    biRank P Q ∘ gridRay (a,b) = hilbert (locusIdeal (scaledDiagonal P Q a b) univ) :=
  funext (biRank_ray _ _ _ _)

theorem scaledDiagonal_dimension (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    dimension (scaledDiagonal P Q a b) univ = dimension (diagonalSeries P Q) univ := by
  let D := diagonalSeries P Q
  let E := scaledDiagonal P Q a b
  let T := seriesPower D (a+b)
  have hd (x : Y) : D x ≠ 0 := outerVector_ne (hp x) (hq x)
  have he (x : Y) : E x ≠ 0 := outerVector_ne (veronese_ne _ (hp x)) (veronese_ne _ (hq x))
  have ht : dimension T univ = dimension D univ :=
    (projective_veronese hd hi.1 (show 0 < a+b by omega)).1
  have h := biRank_monotone hp hq hi
  have h₁ : dimension D univ ≤ dimension E univ := by
    apply (hilbert_numerical (locus_homogeneous _ _)).dim_mono
      (hilbert_numerical (locus_homogeneous _ _)) (locus_hilbert_pos D hd hi.1)
    intro n
    unfold D E scaledDiagonal
    rw [← biRank_diagonal,← biRank_ray]
    exact h ⟨Nat.le_mul_of_pos_left _ ha,Nat.le_mul_of_pos_left _ hb⟩
  have h₂ : dimension E univ ≤ dimension T univ := by
    apply (hilbert_numerical (locus_homogeneous _ _)).dim_mono
      (hilbert_numerical (locus_homogeneous _ _)) (locus_hilbert_pos E he hi.1)
    intro n
    change hilbert (locusIdeal (diagonalSeries (seriesPower P a) (seriesPower Q b)) univ) n ≤
      hilbert (locusIdeal (fun x => veronese (a+b) (D x)) univ) n
    rw [← biRank_ray,hilbert_veronese,← biRank_diagonal,Nat.mul_comm n,Nat.add_mul]
    exact h ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  exact le_antisymm (h₂.trans_eq ht) h₁

theorem biRank_order (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    GridOrder (biRank P Q) (dimension (diagonalSeries P Q) univ + 1) := by
  apply gridOrder_of_rays (biRank_numerical _ _ _ (Or.inl rfl))
    (biRank_numerical _ _ _ (Or.inr rfl))
  intro a ha
  rw [biRank_on_ray,← scaledDiagonal_dimension hp hq hi ha (b := 1) Nat.one_pos]
  exact (hilbert_numerical (locus_homogeneous _ _)).dies

theorem scaledDiagonal_degree (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    projectiveDegree (scaledDiagonal P Q a b) univ =
      gridLead (biRank P Q) (dimension (diagonalSeries P Q) univ) (a,b) := by
  have h := (biRank_order hp hq hi).ray (d := (a,b)) ha hb
  rw [biRank_on_ray,← scaledDiagonal_dimension hp hq hi ha hb] at h
  have h' := (hilbert_numerical (locus_homogeneous (scaledDiagonal P Q a b) univ)).degree
  obtain ⟨_,h₁,h₂⟩ := (h'.and h).exists
  rw [← scaledDiagonal_dimension hp hq hi ha hb]
  exact h₁.symm.trans h₂

end
end Bogomolov
