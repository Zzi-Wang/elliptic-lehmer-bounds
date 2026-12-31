import Bogomolov.ArithSeriesPower

/-! The slope bound can be tested on the whole projective closure.
This removes any requirement that a given set of evaluations already
contain a dense subset of bounded height. -/
namespace Bogomolov
open Module Set Finset MvPolynomial
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}

theorem section_interpolate_span {s : X → F} (hs : s ∈ linearSeries P)
    {f : (I → F) →ₗ[F] F} (hf : ∀ x, s x = f (P x)) {z : I → F}
    (hz : z ∈ Submodule.span F (Set.range P)) (a : MinorRows P) :
    (f z) * chartMinor P a = ∑ i, sectionCoordinates P s (a,i) * z (a i) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,rfl⟩ := h
    have e := congrFun (section_interpolate P hs a) x
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,hf] at e
    exact e
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add,add_mul,hy,hz,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [Pi.add_apply,mul_add]
  | smul c x _ hx =>
    rw [map_smul,smul_eq_mul,mul_assoc,hx,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem cone_evaluation {z : I → F}
    (hz : ∀ p ∈ locusIdeal P univ, eval z p = 0) (n : ℕ) :
    veronese n z ∈ Submodule.span F (Set.range (seriesPower P n)) := by
  by_contra he
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem he
  obtain ⟨p,hp,e⟩ := dual_veronese n f
  have h : p ∈ locusIdeal P univ := by
    refine Ideal.subset_span ⟨⟨n,hp⟩,fun x => ?_⟩
    rw [e]
    exact LinearMap.mem_ker.mp (hk (Submodule.subset_span (Set.mem_range_self x.val)))
  exact hf ((e z).symm.trans (hz p h))

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem sectionSlope_span {s : X → F} (hs : s ∈ linearSeries P) (hn : s ≠ 0)
    {f : (I → F) →ₗ[F] F} (hf : ∀ x, s x = f (P x)) {z : I → F}
    (hz : z ∈ Submodule.span F (Set.range P)) (hz' : f z ≠ 0) :
    sectionSlope P s ≤ absHeight z + Real.log (arithRank P) := by
  have hp : z ≠ 0 := by rintro rfl;exact hz' (map_zero f)
  let u (a : MinorRows P) (i : Fin (arithRank P)) := ((a,i),a i)
  let v := fun q : (MinorRows P × Fin (arithRank P)) × I =>
    sectionCoordinates P s q.1 * z q.2
  have e : (fun a => ∑ i, v (u a i)) = (f z) • chartMinor P :=
    funext fun a => (section_interpolate_span hs hf hz a).symm
  have h := arith_height_sum v u
  rw [e,absHeight_smul _ hz',Fintype.card_fin,
    show absHeight v = _ from absHeight_segre (sectionCoordinates_nonzero P hs hn) hp] at h
  rw [sectionSlope]
  linarith

variable [IsAlgClosed F]

theorem powerSlope_linear (hp : ∀ x, P x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) :
    ∃ B : ℝ, ∀ n, powerSlope P n ≤ n * B := by
  have := locus_prime hi
  obtain ⟨B,hB⟩ := affine_bounded (locusIdeal P univ)
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  refine ⟨B + Real.log (Fintype.card I),fun n => ?_⟩
  apply averageSlope_bound (powerRank_pos hp n)
  intro s hs hn
  obtain ⟨f,hf⟩ := section_linear _ hs
  obtain ⟨p,hp',he⟩ := dual_veronese n f
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp (hp x)
  have hnot : p * MvPolynomial.X i ∉ locusIdeal P univ := by
    intro h
    have h' := locus_eval P h (mem_univ x)
    rw [map_mul,eval_X,he] at h'
    rw [hf] at hx
    exact mul_ne_zero hx hi' h'
  obtain ⟨z,hz,hz',hb⟩ := hB _ hnot
  rw [map_mul,eval_X,he] at hz'
  have hz₀ : z ≠ 0 := Function.ne_iff.mpr ⟨i,right_ne_zero_of_mul hz'⟩
  apply (sectionSlope_span hs hn hf (cone_evaluation hz n) (left_ne_zero_of_mul hz')).trans
  rw [mul_add]
  refine add_le_add ?_ ?_
  · unfold veronese
    rw [absHeight_tensor _ hz₀]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (powerRank_pos hp n))
      (Nat.cast_le.mpr (powerRank_le P n))
    rw [Nat.cast_pow,Real.log_pow] at hl
    exact hl

end
end Bogomolov
