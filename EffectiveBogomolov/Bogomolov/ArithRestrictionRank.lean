import Bogomolov.ArithRegularCurve
import Bogomolov.ArithRestrictionOrder

/-! The rank drop of any nonzero section bounds the ranks on its
zero locus, including auxiliary coordinate systems. -/
namespace Bogomolov
open Set Module Filter
noncomputable section

variable {X Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

theorem biSeries_pull (P : Y → I → F) (Q : Y → J → F) (u : X → Y) (k : Grid) :
    biSeries (P ∘ u) (Q ∘ u) k = (biSeries P Q k).map (arith_pull u).toLinearMap := by
  rw [biSeries,biSeries,series_pull,series_pull,Submodule.map_mul,Submodule.map_pow,
    Submodule.map_pow]

variable [Fintype I] [Fintype J] {u : X → Y} {s : Y → F} {d : ℕ}

theorem biRank_restriction (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hs : s ∈ (linearSeries Q)^d) (hn : s ≠ 0) (ht : ∀ x, s (u x) = 0)
    (m n : ℕ) :
    biRank (P ∘ u) (Q ∘ u) (m,n+d) ≤ biRank P Q (m,n+d) - biRank P Q (m,n) := by
  let f := (arith_pull (F := F) u).toLinearMap
  let W := biSeries P Q (m,n)
  let W' := biSeries P Q (m,n+d)
  have h₀ : s ∈ biSeries P Q (0,d) := by simp [biSeries,hs]
  have h₁ : Module.Finite F W' := biSeries_finite _ _ _
  have h₂ := arith_map_rank f W'
  have he : W'.map f = biSeries (P ∘ u) (Q ∘ u) (m,n+d) :=
    (biSeries_pull P Q u _).symm
  rw [he] at h₂
  let g := (LinearMap.mulRight F s).comp W.subtype
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    by_contra h
    exact biSeries_regular hp hq hi v.prop h₀ h hn hv
  have hr : LinearMap.range g ≤ W' ⊓ LinearMap.ker f := by
    rintro _ ⟨v,rfl⟩
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · have he' : W' = W * biSeries P Q (0,d) := by
        rw [show W' = biSeries P Q ((m,n)+(0,d)) from rfl,biSeries,
          biSeries,show W = biSeries P Q (m,n) from rfl,biSeries]
        simp only [Prod.fst_add,Prod.snd_add,Nat.add_zero,pow_zero,one_mul,pow_add,mul_assoc]
      rw [he']
      exact Submodule.mul_mem_mul v.prop h₀
    · funext x
      change v.val (u x)*s (u x) = 0
      rw [ht,mul_zero]
  have := Submodule.finiteDimensional_of_le
    (show W' ⊓ LinearMap.ker f ≤ W' from inf_le_left)
  have h' := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hg] at h'
  change (finrank F (biSeries (P ∘ u) (Q ∘ u) (m,n+d)):ℤ) ≤
    (finrank F W':ℤ) - finrank F W
  omega


theorem projectiveMixed_restriction_le {r e : ℕ}
    (hr : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) univ)
    (hi' : @IsIrreducible X (zariski (Q ∘ u)) univ)
    (hd : dimension Q univ = r+1+1) (hd' : dimension (Q ∘ u) univ = r+1)
    (hD : projectiveDegree (Q ∘ u) univ = d * projectiveDegree Q univ)
    (hs : s ∈ (linearSeries Q)^d) (hn : s ≠ 0) (ht : ∀ x, s (u x) = 0) :
    projectiveMixed (P ∘ u) (Q ∘ u) 1 ≤ d * projectiveMixed P Q 1 := by
  have h₁ := (hr.diagonal (RegularSeries.refl Q)).irreducible hi
  have h₂ := ((hr.pull u).diagonal (RegularSeries.refl _)).irreducible hi'
  have hp' (x) : (P ∘ u) x ≠ 0 := hp _
  have hq' (x) : (Q ∘ u) x ≠ 0 := hq _
  have h₃ := (hr.diagonal_dimension hq hp hi).trans hd
  have h₄ := ((hr.pull u).diagonal_dimension hq' hp' hi').trans hd'
  have h := biRank_order hp hq h₁
  have g := biRank_order hp' hq' h₂
  rw [h₃] at h
  rw [h₄] at g
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi'.1
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨_,he⟩ := hr.rational
  obtain ⟨_,he'⟩ := (hr.pull u).rational
  rw [← projectiveMixed_right hp' hq' h₂ he',← projectiveMixed_right hp hq h₁ he,
    projectiveMixed,projectiveMixed,h₄,h₃,Nat.sub_zero,Nat.sub_zero] at hD
  rw [projectiveMixed,projectiveMixed,h₄,h₃,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact arith_restriction_lead h g hD (biRank_restriction hp hq h₁ hs hn ht)

end
end Bogomolov
