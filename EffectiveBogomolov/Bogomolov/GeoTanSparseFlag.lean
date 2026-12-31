import Bogomolov.GeoTanRootPolar

/-! Low-cost integral flags in any prescribed positive dimension.
Each step is a saturated hypersurface section with a fixed number
of monomials, in any common degree. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I F A : Type*} [Field F] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] {P : A → I → F} {S : Set A} {k r : ℕ}

theorem geo_sparse_step (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) S) (hs : @IsClosed _ (zariski P) S)
    (hd : 2 ≤ dimension P S) (d : ℕ)
    {G : (Fin (Fintype.card (I × I)) → F) → Prop} (hG : GeoGeneral G) :
    ∃ c : Fin (Fintype.card (I × I)) → F, (∀ i, c i ∈ geoUnity F) ∧ G c ∧
      let f := geoCombination (geoPolarForms I F d) c
      let T := {x ∈ S | eval (P x) f = 0}
      @IsClosed _ (zariski P) T ∧ @IsIrreducible _ (zariski P) T ∧
      ∀ (U : Set A) (l m : ℕ) (b : ℝ), SparseFlag P T U l m b →
        SparseFlag P S U (l+1) (m*(d+1)) (b + Real.log (Fintype.card (I × I)) / ↑(d+1 : ℕ)) := by
  obtain ⟨c,hc',hg,⟨x,hx,he⟩,hT,hiT,hz⟩ := geo_projective_bertini hc hn hi hs hd
    (geoPolarForms_full d) (geoPolarForms_homogeneous d) hG (fun _ => geoUnity F)
    (fun _ => geoUnity_infinite)
  refine ⟨c,hc',hg,hT,hiT,fun U l m b h => ?_⟩
  have hf := geo_form_combination (geoPolarForms_homogeneous (I := I) (F := F) d) c
  have hcut := SparseFlag.cut (a := c) (w := geoPolarWords I d)
    (T := {x ∈ S | eval (P x) (geoCombination (geoPolarForms I F d) c) = 0}) hi
    (fun _ ht => ht.1) (Nat.succ_pos _) hf hx he hz (fun y _ => geoPolarForms_eval _ _ (P y)) h
  rw [geoUnity_height hc',zero_add] at hcut
  exact hcut

theorem geo_sparse_flag_degree (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) S) (hs : @IsClosed _ (zariski P) S)
    (hr : 0 < r) (hd : dimension P S = r + k) (d : ℕ) :
    ∃ T : Set A, @IsClosed _ (zariski P) T ∧ @IsIrreducible _ (zariski P) T ∧
      dimension P T = r ∧ SparseFlag P S T k ((d+1)^k)
        (k * (Real.log (Fintype.card (I × I)) / ↑(d+1 : ℕ))) := by
  induction k generalizing S with
  | zero => exact ⟨S,hs,hi,hd,by simpa using (SparseFlag.nil hi : SparseFlag P S S 0 1 0)⟩
  | succ k ih =>
    obtain ⟨c,_,_,ht,hit,hstep⟩ := geo_sparse_step hc hn hi hs (by omega) d
      (G := fun _ => True) (geo_general_all fun _ => trivial)
    let T := {x ∈ S | eval (P x) (geoCombination (geoPolarForms I F d) c) = 0}
    have hdim : dimension P T = r+k := (hstep T 0 1 0 (.nil hit)).flag.degree hn hd |>.1
    obtain ⟨U,hU,hiU,hdu,hf⟩ := ih hit ht hdim
    refine ⟨U,hU,hiU,hdu,?_⟩
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact hstep _ _ _ _ hf

theorem geo_sparse_flag (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible _ (zariski P) S) (hs : @IsClosed _ (zariski P) S)
    (hr : 0 < r) (hd : dimension P S = r + k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Set A) (m : ℕ) (c : ℝ), @IsClosed _ (zariski P) T ∧
      @IsIrreducible _ (zariski P) T ∧ dimension P T = r ∧ SparseFlag P S T k m c ∧ c < ε := by
  obtain ⟨d,hd'⟩ := exists_nat_gt ((k : ℝ) * Real.log (Fintype.card (I × I)) / ε)
  obtain ⟨T,ht,hit,hdt,hf⟩ := geo_sparse_flag_degree hc hn hi hs hr hd d
  refine ⟨T,_,_,ht,hit,hdt,hf,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm ε,Nat.cast_succ]
  exact (div_lt_iff₀ hε).mp (hd'.trans (lt_add_one _))

end
end Bogomolov