import Bogomolov.ArithSeriesPower
import Mathlib.Combinatorics.Pigeonhole

/-! Saturation of a basepoint-free linear system, in terms of a
finite set of homogeneous identities for powers of the coordinates. -/
namespace Bogomolov
open Module Set Filter
open scoped Pointwise
noncomputable section

variable {X I J F : Type*} [Field F] (P : X → I → F)

theorem series_power_prod_mem {M : Submodule F (X → F)} {f : J → X → F}
    (s : Finset J) (h : ∀ j ∈ s, f j ∈ M) :
    (∏ j ∈ s, f j) ∈ M^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty,pow_zero,Submodule.one_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,pow_succ']
    exact Submodule.mul_mem_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun _ hs => h _ (Finset.mem_insert_of_mem hs))

theorem linearSeries_pow (n : ℕ) :
    linearSeries (seriesPower P n) = (linearSeries P)^n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := series_power_prod_mem (f := fun j x => P x (i j)) Finset.univ
      (fun j _ => coordinate_section P (i j))
    rw [Finset.card_univ,Fintype.card_fin] at h
    have he : (fun x => seriesPower P n x i) = ∏ j, fun x => P x (i j) := by
      funext x
      rw [Finset.prod_apply]
      rfl
    rw [← he] at h
    exact h
  · induction n with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span,Submodule.span_singleton_le_iff_mem]
      have he : (fun x => seriesPower P 0 x (Fin.elim0 : Fin 0 → I)) = 1 := by
        funext x
        simp [seriesPower,veronese]
      rw [← he]
      exact coordinate_section _ _
    | succ n ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro s hs t ht
      have he : t ∈ linearSeries (seriesPower P 1) := by
        have h (i : I) : (fun x => P x i) ∈ linearSeries (seriesPower P 1) := by
          have e : (fun x => P x i) = (fun x => seriesPower P 1 x (fun _ => i)) := by
            ext x
            simp [seriesPower,veronese]
          rw [e]
          exact coordinate_section _ _
        exact (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i)) ht
      exact (seriesPower_prod P n 1).mul_mem (ih hs) he

theorem linearSeries_diagonal (Q : X → J → F) :
    linearSeries (diagonalSeries P Q) = linearSeries P * linearSeries Q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.mul_mem_mul (coordinate_section P i) (coordinate_section Q j)
  · apply Submodule.mul_le.mpr
    have hu : SectionProduct P Q (diagonalSeries P Q) Prod.mk := fun _ _ _ => rfl
    exact fun _ hs _ ht => hu.mul_mem hs ht

def SeriesSaturated (U V : Submodule F (X → F)) (d : ℕ) : Prop :=
  ∃ N : ℕ, U^(N+d) = U^N * V

variable {U V W : Submodule F (X → F)} {d e : ℕ}

theorem SeriesSaturated.power (h : SeriesSaturated U V d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m, U^(n+d*m) = U^n * V^m := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : U^(n+d*m+d) = U^(n+d*m)*V := by
      let k := n+d*m-N
      have he : n+d*m = k+N := by omega
      rw [he,Nat.add_assoc,pow_add U k,hN,pow_add U k,mul_assoc]
    rw [Nat.mul_succ,← Nat.add_assoc,h₁,ih,pow_succ,mul_assoc]

theorem SeriesSaturated.trans (h : SeriesSaturated U V d) (k : SeriesSaturated V W e) :
    SeriesSaturated U W (d*e) := by
  obtain ⟨N,hN⟩ := h.power
  obtain ⟨M,hM⟩ := k
  refine ⟨N+d*M,?_⟩
  rw [Nat.add_assoc,← Nat.mul_add,hN N le_rfl,hM,hN N le_rfl,mul_assoc]


theorem linearSeries_saturated [Fintype I] {m : ℕ} (hd : 0 < d)
    (hV : V ≤ (linearSeries P)^d)
    (h : ∀ i, (fun x => P x i)^(m+d) ∈ (linearSeries P)^m * V) :
    SeriesSaturated (linearSeries P) V d := by
  classical
  let N := m + Fintype.card I * (m+d)
  refine ⟨N,le_antisymm ?_ ?_⟩
  · rw [← linearSeries_pow]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have hcard : Fintype.card I * (m+d) < Fintype.card (Fin (N+d)) := by
      rw [Fintype.card_fin]
      unfold N
      omega
    obtain ⟨i,hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card a hcard
    obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hi.le
    let f (j : Fin (N+d)) (x : X) := P x (a j)
    have hex : (∏ j ∈ T, f j) = (fun x => P x i)^(m+d) := by
      rw [Finset.prod_congr rfl (show ∀ j ∈ T, f j = fun x => P x i from
        fun j hj => by unfold f; rw [(Finset.mem_filter.mp (hT hj)).2]),Finset.prod_const,hc]
    have hsmall := series_power_prod_mem (f := f) (Finset.univ \ T)
      (fun _ _ => coordinate_section P _)
    have hmul := Submodule.mul_mem_mul hsmall (h i)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hc,
      ← mul_assoc,← pow_add,show N+d-(m+d)+m = N by unfold N;omega,← hex,
      Finset.prod_sdiff (Finset.subset_univ _)] at hmul
    have he : (fun x => seriesPower P (N+d) x a) = ∏ j, f j := by
      funext x
      rw [Finset.prod_apply]
      rfl
    rw [← he] at hmul
    exact hmul
  · rw [pow_add (linearSeries P) N d]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (hV hy)

theorem SeriesSaturated.diagonal_power (h : SeriesSaturated U V d) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ n in atTop, (U^a * V)^n = U^((a+d)*n) := by
  obtain ⟨N,hN⟩ := h.power
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_pow,← pow_mul,Nat.add_mul,hN _ (hn.trans (Nat.le_mul_of_pos_left n ha))]

end
end Bogomolov
