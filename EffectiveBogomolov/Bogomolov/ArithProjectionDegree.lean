import Bogomolov.ArithFiniteMap
import Bogomolov.ArithGraphLimit

/-! The geometric projection formula with the actual integral
multiplicity of the finite projection. -/
namespace Bogomolov
open Filter Set
noncomputable section

theorem arith_leading_vanish {r s : ℕ} {a : ℤ} {f : ℕ → ℤ}
    (h : ∀ᶠ n in atTop, diff r f n = a) (hs : r < s) :
    ∀ᶠ n in atTop, diff s f n = 0 := by
  have hd : Dies f (r+1) := by
    unfold Dies
    filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n h₁ h₂
    rw [diff_succ,h₁,h₂,sub_self]
  exact hd.mono hs

theorem arith_leading_block {r s k : ℕ} {a b : ℤ} {f g : ℕ → ℤ}
    (hf : ∀ᶠ n in atTop, diff r f n = a) (hg : ∀ᶠ n in atTop, diff s g n = b)
    (ha : 0 < a) (hb : 0 < b) (h : ∀ n, f n ≤ g n ∧ g n ≤ f (k+n)) :
    r = s ∧ a = b := by
  have hf' : ∀ᶠ n in atTop, diff r (fun n => f (k+n)) n = a := by
    simp_rw [Nat.add_comm k,diff_shift]
    exact (tendsto_add_atTop_nat k).eventually hf
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · exact False.elim (hb.not_ge (arith_parallel_le hg (arith_leading_vanish hf' hrs)
      (fun n => (h n).2)))
  · exact ⟨rfl,le_antisymm (arith_parallel_le hf hg (fun n => (h n).1))
      (arith_parallel_le hg hf' (fun n => (h n).2))⟩
  · exact False.elim (ha.not_ge (arith_parallel_le hf (arith_leading_vanish hg hsr)
      (fun n => (h n).1)))

variable {X A I J F : Type*} [Field F] [Fintype I] [Fintype J] {P : X → I → F}
    {Q : X → J → F} {d : ℕ}

theorem projective_block_degree [Nonempty X]
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hd : 0 < d) {N k t : ℕ} (ht : 0 < t)
    (h : ∀ n, t * powerRank P n ≤ powerRank Q (d*n+N) ∧
      powerRank Q (d*n+N) ≤ t * powerRank P (k+n)) :
    dimension P univ = dimension Q univ ∧
      (t:ℤ) * projectiveDegree P univ = (d:ℤ)^dimension Q univ * projectiveDegree Q univ := by
  have hf : ∀ᶠ n in atTop, diff (dimension P univ)
      (fun n => (t:ℤ) * hilbert (locusIdeal P univ) n) n = t * projectiveDegree P univ := by
    simp_rw [arith_diff_scale]
    exact (hilbert_numerical (locus_homogeneous P univ)).degree.mono
      fun _ he => congrArg ((t:ℤ) * ·) he
  have hg : ∀ᶠ n in atTop, diff (dimension Q univ)
      (fun n => hilbert (locusIdeal Q univ) (d*n+N)) n =
        (d:ℤ)^dimension Q univ * projectiveDegree Q univ :=
    arith_diff_dilate (hilbert_numerical (locus_homogeneous _ _)).degree d hd N
  have h₁ := projectiveDegree_pos P hp univ_nonempty
  have h₂ := projectiveDegree_pos Q hq univ_nonempty
  apply arith_leading_block (k := k) hf hg (by positivity) (by positivity)
  intro n
  simp only [← powerRank_hilbert]
  exact_mod_cast h n

theorem SeriesSaturated.projection_degree (h : SeriesSaturated (linearSeries Q) (linearSeries P) d)
    (hi : @IsIrreducible X (zariski Q) univ) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hd : 0 < d) (hu : linearSeries P ≤ (linearSeries Q)^d) :
    dimension P univ = dimension Q univ ∧ ∃ t : ℕ, 0 < t ∧
      (t:ℤ) * projectiveDegree P univ = (d:ℤ)^dimension Q univ * projectiveDegree Q univ := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨N,k,s,ht,_,hk⟩ := finite_projection_blocks hi hq hu h
  obtain ⟨h₁,h₂⟩ := projective_block_degree hp hq hd ht hk
  exact ⟨h₁,s.card,ht,h₂⟩

variable [AddCommGroup A] {R : A → I → F} {S : Set A} [IsAlgClosed F]

theorem KummerPresentation.doubled_degree (H : KummerPresentation R)
    (hi : @IsIrreducible A (zariski R) S) (k : ℕ) :
    dimension (doubledCoords R S k) univ = dimension R S ∧ ∃ t : ℕ, 0 < t ∧
      (t:ℤ) * projectiveDegree (doubledCoords R S k) univ =
        (4^k:ℤ)^dimension R S * projectiveDegree R S := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  let p := fun x : S => R x
  have hv (x : S) : L.valid (p x) := L.valid_of_represents hL _
  have h := (L.orbit_saturated hv k).projection_degree (arith_restrict_integral hi)
    (fun x => (L.valid_iterate (hv x) k).1) (fun x => (hv x).1) (by positivity) (L.orbit_le p k)
  have he : equalProjective (L.orbitSeries p k) (doubledCoords R S k) :=
    fun x => L.orbit hL x.val k
  rw [he.dimension,he.degree] at h
  unfold dimension projectiveDegree at *
  unfold p at h
  rw [arith_restrict_hilbert] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end
end Bogomolov
