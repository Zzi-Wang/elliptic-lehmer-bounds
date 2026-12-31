import Bogomolov.ArithOrbitDegree
import Bogomolov.ArithCurveIndex

/-! Homogeneous inclusions give continuity of presentations. Iterated
graph embeddings therefore preserve irreducibility on all subsets. -/
namespace Bogomolov
open Set Filter MvPolynomial
noncomputable section

variable {X I J F : Type*} [Field F] [Fintype I] {P : X → I → F} {Q : X → J → F}

theorem series_continuous {d : ℕ} (h : linearSeries Q ≤ (linearSeries P)^d) :
    @Continuous X X (zariski P) (zariski Q) id := by
  rw [← linearSeries_pow] at h
  have he (j : J) : ∃ f : MvPolynomial I F,
      f.IsHomogeneous d ∧ ∀ x, eval (P x) f = Q x j := by
    obtain ⟨g,hg⟩ := section_linear _ (h (coordinate_section Q j))
    obtain ⟨p,hp,e⟩ := dual_veronese d g
    exact ⟨p,hp,fun x => (e _).trans (hg x).symm⟩
  choose p hp ep using he
  exact regular_continuous p hp fun x => ⟨1,one_ne_zero,by ext;simp [ep]⟩

theorem series_irreducible {d : ℕ} (h : linearSeries Q ≤ (linearSeries P)^d)
    (hi : @IsIrreducible X (zariski P) univ) :
    @IsIrreducible X (zariski Q) univ :=
  ⟨hi.1,fun s t hs ht =>
    hi.2 s t (continuous_def.mp (series_continuous h) s hs)
      (continuous_def.mp (series_continuous h) t ht)⟩

theorem seriesPower_irreducible (hi : @IsIrreducible X (zariski P) univ) (d : ℕ) :
    @IsIrreducible X (zariski (seriesPower P d)) univ :=
  series_irreducible (linearSeries_pow P d).le hi

omit [Fintype I] in
theorem series_diagonal_le {a b : ℕ} {T : Type*} {R : X → T → F}
    (hQ : linearSeries Q ≤ (linearSeries P)^a) (hR : linearSeries R ≤ (linearSeries P)^b) :
    linearSeries (diagonalSeries Q R) ≤ (linearSeries P)^(a+b) := by
  rw [linearSeries_diagonal,pow_add]
  exact Submodule.mul_le.mpr fun _ hu _ hv => Submodule.mul_mem_mul (hQ hu) (hR hv)

variable {m : ℕ} (L : QuarticLift I F m)

theorem QuarticLift.orbit_le (P : X → I → F) (k : ℕ) :
    linearSeries (L.orbitSeries P k) ≤ (linearSeries P)^(4^k) := by
  induction k with
  | zero => rw [pow_zero,pow_one];exact le_rfl
  | succ k ih =>
    rw [pow_succ,pow_mul]
    have h : linearSeries (L.orbitSeries P (k+1)) ≤ (linearSeries (L.orbitSeries P k))^4 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (fun x => L.step^[k+1] (P x) i) ∈ _
      simp_rw [Function.iterate_succ_apply']
      exact linearSeries_eval _ _
    apply h.trans
    exact pow_le_pow_left ih 4

theorem QuarticLift.graph_le (P : X → I → F) (k : ℕ) :
    linearSeries (L.graphSeries P k) ≤ (linearSeries P)^(1+4^k) :=
  series_diagonal_le (by rw [pow_one]) (L.orbit_le P k)

theorem QuarticLift.graph_irreducible (hi : @IsIrreducible X (zariski P) univ) (k : ℕ) :
    @IsIrreducible X (zariski (L.graphSeries P k)) univ :=
  series_irreducible (L.graph_le P k) hi

theorem QuarticLift.graph_ne (hp : ∀ x, L.valid (P x)) (k : ℕ) (x : X) :
    L.graphSeries P k x ≠ 0 :=
  outerVector_ne (hp x).1 (L.valid_iterate (hp x) k).1

theorem QuarticLift.graph_eventually (hp : ∀ x, L.valid (P x)) (k : ℕ) :
    ∀ᶠ n in atTop, (linearSeries (L.graphSeries P k))^n =
      (linearSeries P)^((1+4^k)*n) := by
  simpa only [graphSeries,linearSeries_diagonal,pow_one] using
    (L.orbit_saturated hp k).diagonal_power (show 0 < 1 by decide)

end
end Bogomolov
