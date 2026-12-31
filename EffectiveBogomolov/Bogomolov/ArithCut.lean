import Bogomolov.ArithLeading
import Bogomolov.Locus

/-! Hypersurface restriction in arbitrary dimension. Saturating by the
irrelevant ideal does not affect the eventual homogeneous pieces. -/
namespace Bogomolov
open Filter MvPolynomial Set
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem arith_cut_diff {H G : ℕ → ℤ} {r d : ℕ} {a : ℤ}
    (h : ∀ᶠ n in atTop, diff (r+1) H n = a)
    (e : ∀ᶠ n in atTop, H (n+d) = H n + G (n+d)) :
    ∀ᶠ n in atTop, diff r G n = d*a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hu : (fun n => G (n+d)) =ᶠ[atTop] (fun n => H (n+d) - H n) :=
    e.mono fun n hn => by simp only [hn,add_sub_cancel_left]
  have ht (n : ℕ) (hn : N ≤ n) (m : ℕ) :
      diff r H (n+m) - diff r H n = m*a := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h' := hN (n+m) (by omega)
      rw [diff_succ] at h'
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (arith_diff_congr hu r)
  filter_upwards [eventually_ge_atTop (N+M+d)] with n hn
  have h' := hM (n-d) (by omega)
  simp only [diff_shift,diff_sub] at h'
  rw [ht _ (by omega),Nat.sub_add_cancel (by omega)] at h'
  exact h'

variable {I F A : Type*} [Field F] {U V : Ideal (MvPolynomial I F)}

def GradedSaturation (U V : Ideal (MvPolynomial I F)) : Prop :=
  U ≤ V ∧ ∀ p ∈ V, ∀ d : ℕ, p.IsHomogeneous d →
    ∀ᶠ n in atTop, ∀ q : MvPolynomial I F, q.IsHomogeneous n → q*p ∈ U

theorem gradedSaturation_step (hu : U.IsHomogeneous (homogeneousSubmodule I F))
    {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : ∀ᶠ n in atTop, ∀ q : MvPolynomial I F, q.IsHomogeneous n → q*p ∈ U) :
    ∀ᶠ n in atTop, piece U n = piece (U ⊔ Ideal.span {p}) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+d)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ n)
  rw [Nat.add_comm d m,piece_cut hu hp,eq_comm,sup_eq_left]
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(show q.IsHomogeneous m from hq).mul hp,hN m (by omega) q hq⟩

variable [Finite I]

theorem GradedSaturation.pieces (h : GradedSaturation U V)
    (hu : U.IsHomogeneous (homogeneousSubmodule I F))
    (hv : V.IsHomogeneous (homogeneousSubmodule I F)) :
    ∀ᶠ n in atTop, piece U n = piece V n := by
  have wf : WellFounded (fun U V : Ideal (MvPolynomial I F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    rcases h.1.eq_or_lt with he|hlt
    · exact Eventually.of_forall fun _ => by rw [he]
    obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hlt.not_ge
    change p ∈ V at hp
    change p ∉ U at hp'
    rw [mem_iff_homogeneousComponent_mem hu p] at hp'
    obtain ⟨d,hd⟩ := not_forall.mp hp'
    let f := homogeneousComponent d p
    have hf : f.IsHomogeneous d := homogeneousComponent_isHomogeneous ..
    have hfv : f ∈ V := homogeneousComponent_mem_of_mem hv hp d
    have hfs : U < U ⊔ Ideal.span {f} :=
      lt_of_le_not_ge le_sup_left fun he => hd (he ((le_sup_right : Ideal.span {f} ≤
        U ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _))))
    have h' : GradedSaturation (U ⊔ Ideal.span {f}) V :=
      ⟨sup_le h.1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfv)),
        fun p hp d hd => (h.2 p hp d hd).mono fun n hn q hq =>
          (le_sup_left : U ≤ U ⊔ Ideal.span {f}) (hn q hq)⟩
    have hfh : (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule I F) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
    filter_upwards [gradedSaturation_step hu hf (h.2 f hfv d hf),
      ih _ hfs h' (hu.sup hfh)] with n hn hn'
    exact hn.trans hn'


theorem arith_hypersurface_degree {P : A → I → F} {S T : Set A}
    (hp : ∀ x, P x ≠ 0) (hi : @IsIrreducible A (zariski P) S)
    {r d : ℕ} (hr : dimension P S = r+1) (hd : 0 < d)
    {f : MvPolynomial I F} (hf : f.IsHomogeneous d)
    {x : A} (hx : x ∈ S) (he : eval (P x) f ≠ 0)
    (hs : GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T)) :
    dimension P T = r ∧ projectiveDegree P T = d * projectiveDegree P S := by
  have hh : (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule I F) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
  have hn : f ≠ 0 := by rintro rfl;exact he (map_zero _)
  have hl := hs.pieces ((locus_homogeneous P S).sup hh) (locus_homogeneous P T)
  have h : ∀ᶠ n in atTop, hilbert (locusIdeal P S) (n+d) =
      hilbert (locusIdeal P S) n + hilbert (locusIdeal P T) (n+d) := by
    filter_upwards [(tendsto_add_atTop_nat d).eventually hl] with n h'
    have e := hilbert_cut (locus_homogeneous P S) hf hn n
    rw [locus_colon P hi hf hx he] at e
    apply e.trans
    unfold hilbert
    rw [h']
  have hD := (hilbert_numerical (locus_homogeneous P S)).degree
  unfold dimension at hr
  rw [hr] at hD
  have hpos := projectiveDegree_pos P hp hi.1
  apply arith_leading_unique (arith_cut_diff hD h)
  change (d:ℤ)*projectiveDegree P S ≠ 0
  positivity

end
end Bogomolov
