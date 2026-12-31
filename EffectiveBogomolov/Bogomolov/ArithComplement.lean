import Bogomolov.ArithRestrictionRank
import Bogomolov.ArithMixedAdd

/-! A regular projective presentation admits a complementary system
on the original projective model. Its product becomes a saturated
subsystem of a fixed power of the initial polarization. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {X Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F} {d : ℕ}

def complementSpace (Q : Y → J → F) (P : Y → I → F) (d : ℕ) : Submodule F (Y → F) where
  carrier := {c | ∀ i, c * (fun x => P x i) ∈ (linearSeries Q)^d}
  zero_mem' := fun _ => by rw [zero_mul];exact Submodule.zero_mem _
  add_mem' := fun h h' i => by rw [add_mul];exact Submodule.add_mem _ (h i) (h' i)
  smul_mem' := fun a _ h i => by rw [smul_mul_assoc];exact Submodule.smul_mem _ a (h i)

theorem SeriesSaturated.pull (h : SeriesSaturated (linearSeries Q) (linearSeries P) d)
    (u : X → Y) :
    SeriesSaturated (linearSeries (Q ∘ u)) (linearSeries (P ∘ u)) d := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  rw [series_pull,series_pull,← Submodule.map_pow,hN,Submodule.map_mul,
    Submodule.map_pow]

theorem RegularSeries.successor (h : RegularSeries Q P d) (hq : ∀ x, Q x ≠ 0) :
    RegularSeries Q P (d+1) := by
  intro x
  obtain ⟨c,hc,he⟩ := h x
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hq x)
  refine ⟨c * (fun y => Q y j),mul_ne_zero hc hj,fun i => ?_⟩
  rw [mul_right_comm,pow_succ]
  exact Submodule.mul_mem_mul (he i) (coordinate_section Q j)

variable [Fintype I] [Fintype J]

theorem complementSpace_finite (hp : ∀ x, P x ≠ 0) (Q : Y → J → F) (d : ℕ) :
    Module.Finite F (complementSpace Q P d) := by
  let W := (linearSeries Q)^d
  let U := complementSpace Q P d
  have : Module.Finite F W :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (linearSeries_finite Q)).pow _)
  let f : U →ₗ[F] I → W := LinearMap.pi fun i =>
    LinearMap.codRestrict W ((LinearMap.mulRight F (fun x => P x i)).domRestrict U)
      (fun c => c.prop i)
  apply Module.Finite.of_injective f
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
  have h : c.val x * P x i = 0 := congrFun (congrArg Subtype.val (congrFun hc i)) x
  exact (mul_eq_zero.mp h).resolve_right hi

theorem RegularSeries.complement (h : RegularSeries Q P d) (hp : ∀ x, P x ≠ 0) :
    ∃ n, ∃ T : Y → Fin n → F, (∀ x, T x ≠ 0) ∧ RegularSeries Q T d ∧
      linearSeries (diagonalSeries P T) ≤ (linearSeries Q)^d := by
  have hf := Module.Finite.iff_fg.mp (complementSpace_finite hp Q d)
  obtain ⟨n,v,hv⟩ := arith_finite_generators _ hf
  let T (x : Y) (j : Fin n) := v j x
  have hm (j : Fin n) : v j ∈ complementSpace Q P d := by
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self _)
  refine ⟨n,T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,he⟩ := h x
    have hz : complementSpace Q P d ≤ LinearMap.ker (LinearMap.proj x) := by
      rw [← hv,Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun hx j)
    exact hc (LinearMap.mem_ker.mp (hz (show c ∈ complementSpace Q P d from he)))
  · intro x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hp x)
    refine ⟨fun y => P y i,hi,fun j => ?_⟩
    rw [mul_comm]
    exact hm j i
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change (fun x => P x i) * v j ∈ (linearSeries Q)^d
    rw [mul_comm]
    exact hm j i


omit [Fintype I] in
theorem series_of_homogeneous {p : MvPolynomial J F} (hp : p.IsHomogeneous d) :
    (fun x => eval (Q x) p) ∈ (linearSeries Q)^d := by
  obtain ⟨a,he⟩ := homogeneous_tensor hp
  have h : (fun x => eval (Q x) p) = ∑ i, a i • (fun x => seriesPower Q d x i) := by
    funext x
    rw [Finset.sum_apply,he]
    rfl
  rw [h,← linearSeries_pow]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (coordinate_section _ _)

theorem series_saturation [IsAlgClosed F] (hc : projectivelyClosed Q) (hp : ∀ x, P x ≠ 0)
    (hd : 0 < d) (hl : linearSeries P ≤ (linearSeries Q)^d) :
    SeriesSaturated (linearSeries Q) (linearSeries P) d := by
  have he (i : I) : ∃ p : MvPolynomial J F,
      p.IsHomogeneous d ∧ ∀ x, eval (Q x) p = P x i := by
    have h := hl (coordinate_section P i)
    rw [← linearSeries_pow] at h
    obtain ⟨g,hg⟩ := section_linear _ h
    obtain ⟨p,hp',he'⟩ := dual_veronese d g
    exact ⟨p,hp',fun x => (he' _).trans (hg x).symm⟩
  choose p h₁ h₂ using he
  obtain ⟨m,q,hq,heq⟩ := homogeneous_certificate hc p h₁ (fun x => by
    rw [show (fun i => eval (Q x) (p i)) = P x from funext fun i => h₂ i x]
    exact hp x)
  apply linearSeries_saturated Q (m := m) hd hl
  intro j
  have he' : (fun x => Q x j)^(m+d) =
      ∑ i, (fun x => eval (Q x) (q (j,i))) * (fun x => P x i) := by
    funext x
    rw [Pi.pow_apply,← heq x j,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h₂];rfl
  rw [he']
  exact Submodule.sum_mem _ fun _ _ => Submodule.mul_mem_mul
    (series_of_homogeneous (hq _)) (coordinate_section P _)

theorem RegularSeries.saturated_complement [IsAlgClosed F] (h : RegularSeries Q P d)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q) :
    ∃ n, ∃ T : Y → Fin n → F, (∀ x, T x ≠ 0) ∧ RegularSeries Q T (d+1) ∧
      SeriesSaturated (linearSeries Q) (linearSeries (diagonalSeries P T)) (d+1) := by
  obtain ⟨n,T,hT,hr,hl⟩ := (h.successor hq).complement hp
  exact ⟨n,T,hT,hr,series_saturation hc (diagonal_nonzero hp hT) (Nat.succ_pos _) hl⟩

end
end Bogomolov
