import Bogomolov.ArithPowerReplication
import Bogomolov.ArithGeometricIndex

/-! Uniform replication of subspaces in the original homogeneous
coordinate ring of an irreducible projective point family. -/
namespace Bogomolov
open Module Filter Set
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}

theorem arith_homogeneous_rank [TopologicalSpace X] [IrreducibleSpace X]
    (hp : @Continuous X X _ (zariski P) id)
    {M : Ideal (X → F)} [M.IsMaximal] (hM : vanishOpenIdeal X F ≤ M)
    {p : ℕ} {W : Submodule F (X → F)} (hw : W ≤ (linearSeries P)^p) :
    finrank F (W.map (Ideal.Quotient.mkₐ F M).toLinearMap) = finrank F W := by
  let f := (Ideal.Quotient.mkₐ F M).toLinearMap
  have h : Function.Injective (f.comp W.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    apply Subtype.ext
    by_contra hn
    have he := hw s.prop
    rw [← linearSeries_pow] at he
    exact vanishOpenIdeal_regular hM (seriesPower_open hp he) hn hs
  have he := LinearMap.finrank_range_of_inj h
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  exact he

theorem linearSeries_replication [Infinite F] (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    ∃ C, PowerReplication (linearSeries P) (dimension P univ) C := by
  let _ := zariski P
  have : PreirreducibleSpace X := ⟨hi.2⟩
  have : IrreducibleSpace X := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ (vanishOpenIdeal_proper X F)
  let _ := Ideal.Quotient.field M
  let f := Ideal.Quotient.mkₐ F M
  let U := linearSeries P
  let V := U.map f.toLinearMap
  have hc : @Continuous X X _ (zariski P) id := continuous_id
  have he : powerSize V = hilbert (locusIdeal P univ) := by
    funext n
    unfold V U
    rw [powerSize,← Submodule.map_pow,← powerRank_hilbert,powerRank_series]
    exact congrArg Nat.cast (arith_homogeneous_rank hc hm le_rfl)
  have hV : PowerOrder V (dimension P univ) := by
    rw [PowerOrder,he]
    exact ⟨_,projectiveDegree_pos P hp hi.1,(hilbert_numerical (locus_homogeneous P univ)).degree⟩
  have hU : U.FG := Module.Finite.iff_fg.mp (linearSeries_finite _)
  obtain ⟨C,hC⟩ := power_replication (hU.map f.toLinearMap) hV
  refine ⟨C,?_⟩
  intro n hn p hpn W hW m hm' k hk
  have h₀ : W.map f.toLinearMap ≤ V^p := by
    unfold V
    rw [← Submodule.map_pow]
    exact Submodule.map_mono hW
  have hl := hC n hn p hpn _ h₀ m hm' k hk
  rw [← Submodule.map_pow,← Submodule.map_pow,← Submodule.map_mul,
    arith_homogeneous_rank hc hm hW] at hl
  have : Module.Finite F ↥(U^p : Submodule F (X → F)) := Module.Finite.iff_fg.mpr (hU.pow _)
  have hw := Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hW)
  have : Module.Finite F ↥(W^m*U^k : Submodule F (X → F)) :=
    Module.Finite.iff_fg.mpr ((hw.pow _).mul (hU.pow _))
  exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Submodule.finrank_map_le f.toLinearMap _)) _)

end
end Bogomolov
