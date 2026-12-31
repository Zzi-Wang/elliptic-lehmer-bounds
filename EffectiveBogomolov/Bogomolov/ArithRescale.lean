import Bogomolov.ArithGraphComparison

/-! The curve volume does not depend on choices of lifts of the
projective points. The lifts may be rescaled separately at each point. -/
namespace Bogomolov
open Set Filter Topology Module
noncomputable section
variable {X I F : Type*} [Field F] {P Q : X → I → F}

def equalProjective (P Q : X → I → F) :=
  ∀ x, ∃ c : F, c ≠ 0 ∧ P x = c • Q x

theorem equalProjective.symm (h : equalProjective P Q) : equalProjective Q P := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [he,inv_smul_smul₀ hc]⟩

theorem equalProjective.continuous (h : equalProjective P Q) :
    @Continuous X X (zariski P) (zariski Q) id := by
  apply regular_continuous (fun i => MvPolynomial.X i) (fun _ => MvPolynomial.isHomogeneous_X F _)
  intro x
  simpa using h x

theorem equalProjective.topology (h : equalProjective P Q) : zariski P = zariski Q :=
  TopologicalSpace.ext (funext fun s => propext
    ⟨fun hs => continuous_def.mp h.symm.continuous s hs,
      fun hs => continuous_def.mp h.continuous s hs⟩)

theorem equalProjective.power (h : equalProjective P Q) (n : ℕ) :
    equalProjective (seriesPower P n) (seriesPower Q n) := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  refine ⟨c^n,pow_ne_zero _ hc,?_⟩
  funext i
  simp [seriesPower,veronese,he,Finset.prod_mul_distrib]

theorem equalProjective.span (h : equalProjective P Q) :
    Submodule.span F (Set.range P) = Submodule.span F (Set.range Q) := by
  have le {P Q : X → I → F} (h : equalProjective P Q) :
      Submodule.span F (Set.range P) ≤ Submodule.span F (Set.range Q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,_,he⟩ := h x
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  exact le h |>.antisymm (le h.symm)

variable [Fintype I]

theorem equalProjective.hilbert (h : equalProjective P Q) :
    Bogomolov.hilbert (locusIdeal P univ) = Bogomolov.hilbert (locusIdeal Q univ) := by
  funext n
  rw [← powerRank_hilbert,← powerRank_hilbert]
  exact congrArg (fun W : Submodule F ((Fin n → I) → F) => (finrank F W:ℤ)) (h.power n).span

theorem equalProjective.dimension (h : equalProjective P Q) :
    Bogomolov.dimension P univ = Bogomolov.dimension Q univ := congrArg dimOf h.hilbert

theorem equalProjective.degree (h : equalProjective P Q) :
    projectiveDegree P univ = projectiveDegree Q univ := congrArg degreeOf h.hilbert

theorem arithRank_pos [Nonempty X] (hp : ∀ x, P x ≠ 0) : 0 < arithRank P := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let W := Submodule.span F (Set.range P)
  let y : W := ⟨P x,Submodule.subset_span (Set.mem_range_self _)⟩
  have : Nontrivial W := ⟨⟨y,0,fun h => hp x (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos (R := F) (M := W)

omit [Fintype I] in
theorem seriesDomain_scalar {c : X → F} (hc : ∀ x, c x ≠ 0) :
    SeriesDomain P (fun x (_ : Unit) => c x) := by
  intro s _ t ht hs₀ ht₀
  have h : linearSeries (fun x (_ : Unit) => c x) = Submodule.span F {c} := by
    unfold linearSeries
    rw [Set.range_const]
  rw [h,Submodule.mem_span_singleton] at ht
  obtain ⟨a,rfl⟩ := ht
  have ha : a ≠ 0 := by rintro rfl;exact ht₀ (zero_smul _ _)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hs₀
  exact Function.ne_iff.mpr ⟨x,mul_ne_zero hx (mul_ne_zero ha (hc x))⟩


variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem equalProjective.average [Nonempty X] (h : equalProjective P Q)
    (hp : ∀ x, P x ≠ 0) :
    averageSlope P ≤ averageSlope Q + Real.log (arithRank P) := by
  choose c hc he using h.symm
  let B := fun x (_ : Unit) => c x
  have hb (x : X) : B x ≠ 0 := Function.ne_iff.mpr ⟨(),hc x⟩
  have hu : SectionProduct P B Q (fun i _ => i) := by
    intro x i _
    rw [he]
    exact mul_comm _ _
  have hm := hu.average (seriesDomain_scalar hc) (arithRank_pos hp) (arithRank_pos hb)
  have hr : arithRank B = 1 := by
    have h₁ := arithRank_pos hb
    have h₂ : arithRank B ≤ finrank F (Unit → F) := Submodule.finrank_le _
    rw [Module.finrank_pi,Fintype.card_unit] at h₂
    omega
  have heq : arithRank Q = arithRank P :=
    congrArg (fun W : Submodule F (I → F) => finrank F W) h.symm.span
  rw [hr,Nat.cast_one,add_sub_cancel_right,mul_one,heq] at hm
  have h₁ := le_of_mul_le_mul_left hm (Nat.cast_pos.mpr (arithRank_pos hp))
  linarith [averageSlope_nonneg B]

variable [IsAlgClosed F]

theorem equalProjective.slope_le (h : equalProjective P Q)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible X (zariski P) univ)
    (hd : Bogomolov.dimension P univ = 1) :
    curveSlope P ≤ curveSlope Q := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hq (x : X) : Q x ≠ 0 := by
    obtain ⟨_,hc,he⟩ := h.symm x
    rw [he]
    exact smul_ne_zero hc (hp x)
  have hi' : @IsIrreducible X (zariski Q) univ := h.topology ▸ hi
  have hd' := h.dimension.symm.trans hd
  have hh := (curveSlope_tendsto hq hi' hd').add (powerRank_log_limit hp hd)
  rw [add_zero] at hh
  apply le_of_tendsto_of_tendsto (curveSlope_tendsto hp hi hd) hh
  filter_upwards with n
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    ((h.power n).average (fun x => veronese_ne n (hp x))) (Nat.cast_nonneg _)

theorem equalProjective.slope (h : equalProjective P Q)
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible X (zariski P) univ)
    (hd : Bogomolov.dimension P univ = 1) :
    curveSlope P = curveSlope Q := by
  have hq (x : X) : Q x ≠ 0 := by
    obtain ⟨_,hc,he⟩ := h.symm x
    rw [he]
    exact smul_ne_zero hc (hp x)
  exact le_antisymm (h.slope_le hp hi hd)
    (h.symm.slope_le hq (h.topology ▸ hi) (h.dimension.symm.trans hd))

end
end Bogomolov
