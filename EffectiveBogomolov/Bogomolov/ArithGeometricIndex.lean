import Bogomolov.ArithBiMixed
import Bogomolov.ArithDegreeReduction

/-! The geometric Hodge index and log concavity of the actual
bihomogeneous Hilbert coefficients of an irreducible projective set.
Passing to the residue field below is faithful on every homogeneous
piece, by nonvanishing on a nonempty open set. -/
namespace Bogomolov
open Module Set
noncomputable section

variable {Y I J F : Type*} [Field F]

def vanishOpenIdeal (Y F : Type*) [TopologicalSpace Y] [IrreducibleSpace Y] [Field F] :
    Ideal (Y → F) where
  carrier := {s | ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, s x = 0}
  zero_mem' := ⟨univ,isOpen_univ,univ_nonempty,fun _ _ => rfl⟩
  add_mem' := by
    rintro s t ⟨U,hu,hu',hs⟩ ⟨V,hv,hv',ht⟩
    exact ⟨U ∩ V,hu.inter hv,nonempty_preirreducible_inter hu hv hu' hv',
      fun x hx => by rw [Pi.add_apply,hs x hx.1,ht x hx.2,zero_add]⟩
  smul_mem' := by
    rintro a s ⟨U,hu,hu',hs⟩
    exact ⟨U,hu,hu',fun x hx => by rw [smul_eq_mul,Pi.mul_apply,hs x hx,mul_zero]⟩

theorem vanishOpenIdeal_proper (Y F : Type*) [TopologicalSpace Y] [IrreducibleSpace Y] [Field F] :
    vanishOpenIdeal Y F ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  rintro ⟨U,_,⟨x,hx⟩,h⟩
  exact one_ne_zero (h x hx : (1:F) = 0)

theorem vanishOpenIdeal_regular [TopologicalSpace Y] [IrreducibleSpace Y]
    {M : Ideal (Y → F)} [M.IsMaximal] (hM : vanishOpenIdeal Y F ≤ M)
    {s : Y → F} (hs : IsOpen {x | s x ≠ 0}) (hn : s ≠ 0) :
    Ideal.Quotient.mk M s ≠ 0 := by
  intro h
  have he : s⁻¹*s-1 ∈ vanishOpenIdeal Y F :=
    ⟨_,hs,Function.ne_iff.mp hn,fun x hx => by
      rw [Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,Pi.one_apply,inv_mul_cancel₀ hx,sub_self]⟩
  have ht := Ideal.Quotient.eq.mpr (hM he)
  rw [map_mul,h,mul_zero,map_one] at ht
  exact zero_ne_one ht

variable [Fintype I] [Fintype J] {P : Y → I → F} {Q : Y → J → F}

theorem biRank_in_field (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (M : Ideal (Y → F)) [M.IsMaximal]
    (hM : @vanishOpenIdeal Y F (zariski (diagonalSeries P Q))
      (@IrreducibleSpace.mk Y (zariski (diagonalSeries P Q))
        (@PreirreducibleSpace.mk Y (zariski (diagonalSeries P Q)) hi.2)
        (Set.nonempty_iff_univ_nonempty.mpr hi.1)) _ ≤ M) :
    let f := Ideal.Quotient.mkₐ F M
    biRank P Q = biSpaceRank ((linearSeries P).map f.toLinearMap)
      ((linearSeries Q).map f.toLinearMap) := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace Y := ⟨hi.2⟩
  have : IrreducibleSpace Y := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  intro f
  funext k
  let S := biSeries P Q k
  have hinj : Function.Injective (f.toLinearMap.comp S.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    apply Subtype.ext
    by_contra hn
    exact vanishOpenIdeal_regular hM (biSeries_open hp hq s.prop) hn hs
  have he := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  unfold S biSeries at he
  rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow] at he
  exact congrArg Nat.cast he.symm

variable [Infinite F]

theorem biRank_index (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (i j : ℕ) (hd : i+j+2 = dimension (diagonalSeries P Q) univ) :
    adjacentDegree (biRank P Q) i j := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace Y := ⟨hi.2⟩
  have : IrreducibleSpace Y := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ (vanishOpenIdeal_proper Y F)
  let _ := Ideal.Quotient.field M
  let f := (Ideal.Quotient.mkₐ F M).toLinearMap
  have hU := (Module.Finite.iff_fg.mp (linearSeries_finite P)).map f
  have hV := (Module.Finite.iff_fg.mp (linearSeries_finite Q)).map f
  have h := biRank_order hp hq hi
  have he := biRank_in_field hp hq hi M hm
  rw [← hd,he] at h
  rw [he]
  exact biSpace_index hU hV i j h

theorem projectiveMixed_logConcave (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (i : ℕ) (hd : i+2 ≤ dimension (diagonalSeries P Q) univ) :
    projectiveMixed P Q i * projectiveMixed P Q (i+2) ≤ projectiveMixed P Q (i+1)^2 := by
  let r := dimension (diagonalSeries P Q) univ
  have h := biRank_index hp hq hi i (r-(i+2)) (by unfold r;omega)
  unfold adjacentDegree at h
  rw [show r-(i+2)+2 = r-i by unfold r;omega,
    show r-(i+2)+1 = r-(i+1) by unfold r;omega,mul_comm] at h
  exact h

end
end Bogomolov
