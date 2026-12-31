import Bogomolov.ArithBlockCount
import Bogomolov.ArithBiRational

/-! A saturated projection has the expected integral generic
multiplicity. The same monomial multipliers work in every degree. -/
namespace Bogomolov
open Module Filter Finset
noncomputable section
variable {X I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : X → I → F} {Q : X → J → F} {d : ℕ}

theorem linearSeries_multiplicative (hi : @IsIrreducible X (zariski Q) Set.univ) :
    MultiplicativeSeries (linearSeries Q) := by
  let _ := zariski Q
  have : PreirreducibleSpace X := ⟨hi.2⟩
  intro n m
  rw [← linearSeries_pow,← linearSeries_pow]
  exact seriesPower_domain (P := Q) (Q := Q) continuous_id continuous_id _ _

def monomialColumns (Q : X → J → F) (N : ℕ) (i : Fin N → J) (x : X) :=
  seriesPower Q N x i

omit [Fintype J] in
theorem monomialColumns_span (Q : X → J → F) (N : ℕ) :
    Submodule.span F (Set.range (monomialColumns Q N)) = (linearSeries Q)^N :=
  linearSeries_pow Q N

theorem finite_projection_blocks (hi : @IsIrreducible X (zariski Q) Set.univ)
    (hq : ∀ x, Q x ≠ 0) (hu : linearSeries P ≤ (linearSeries Q)^d)
    (hs : SeriesSaturated (linearSeries Q) (linearSeries P) d) :
    ∃ (N k : ℕ) (s : Finset (Fin N → J)), 0 < s.card ∧
      FreeBlock (linearSeries P) (monomialColumns Q N) s ∧
      ∀ n, s.card * powerRank P n ≤ powerRank Q (d*n+N) ∧
        powerRank Q (d*n+N) ≤ s.card * powerRank P (k+n) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨N,hN⟩ := hs.power
  have hP := Module.Finite.iff_fg.mp (linearSeries_finite P)
  obtain ⟨s,k,hf,hk⟩ := freeBlock_count (linearSeries_multiplicative hi) hu hP
    (monomialColumns_span Q N)
  have he (n : ℕ) : powerRank Q (d*n+N) =
      finrank F ↥((linearSeries Q)^N*(linearSeries P)^n : Submodule F (X → F)) := by
    rw [powerRank_series,Nat.add_comm,hN N le_rfl]
  have hn := powerRank_pos hq (d*0+N)
  rw [he] at hn
  have hpos : 0 < s.card := Nat.pos_of_mul_pos_right (hn.trans_le (hk 0))
  refine ⟨N,k,s,hpos,hf,fun n => ⟨?_,?_⟩⟩
  · have : Module.Finite F ↥((linearSeries P)^n : Submodule F (X → F)) :=
      Module.Finite.iff_fg.mpr (hP.pow _)
    have hQ := Module.Finite.iff_fg.mp (linearSeries_finite Q)
    have : Module.Finite F ↥((linearSeries Q)^N*(linearSeries P)^n : Submodule F (X → F)) :=
      Module.Finite.iff_fg.mpr ((hQ.pow _).mul (hP.pow _))
    have hle : multiplierSpace (monomialColumns Q N) s ≤ (linearSeries Q)^N := by
      rw [← monomialColumns_span]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    rw [he,powerRank_series,← hf.rank (le_refl ((linearSeries P)^n))]
    exact Submodule.finrank_mono (Submodule.mul_le.mpr fun _ ha _ hb =>
      Submodule.mul_mem_mul (hle ha) hb)
  · rw [he,powerRank_series]
    exact hk n

end
end Bogomolov
