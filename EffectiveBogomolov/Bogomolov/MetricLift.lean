import Bogomolov.Veronese

/-! Coordinate lifts of doubling.  Both the quartics and the inverse-ideal
certificate are recorded by finite coefficient arrays.  This makes descent
to a single field and extension to local fields literal coefficient maps. -/
namespace Bogomolov
noncomputable section

variable {I J F L M : Type*} [Fintype I] [Field F] [Field L] [Field M]
    {d m : ℕ}

/-- Evaluation of homogeneous tensor coefficients, with ordered monomials. -/
def homogeneousEval (a : J × (Fin d → I) → F) (x : I → F) (j : J) :=
  ∑ u : Fin d → I, a (j,u) * ∏ k, x (u k)

theorem homogeneousEval_scale (a : J × (Fin d → I) → F) (c : F) (x : I → F) :
    homogeneousEval a (c • x) = (c^d) • homogeneousEval a x := by
  funext j
  simp only [homogeneousEval,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem homogeneousEval_map (a : J × (Fin d → I) → F) (σ : F →+* L) (x : I → F) :
    homogeneousEval (σ ∘ a) (σ ∘ x) = σ ∘ homogeneousEval a x := by
  funext j
  simp [homogeneousEval]

theorem homogeneousEval_of_poly (f : J → MvPolynomial I F)
    (hf : ∀ j, (f j).IsHomogeneous d) :
    ∃ a : J × (Fin d → I) → F, ∀ x j, homogeneousEval a x j = MvPolynomial.eval x (f j) := by
  choose a ha using fun j => homogeneous_tensor (hf j)
  exact ⟨fun z => a z.1 z.2,fun x j => (ha j x).symm⟩

/-- The lift is defined on the cone. Its coefficients include the
degree-m certificate, whose identity is required only on the orbit. -/
structure QuarticLift (I F : Type*) (m : ℕ) where
  coeff : I × (Fin 4 → I) → F
  inverse : (I × I) × (Fin m → I) → F

def QuarticLift.map (Q : QuarticLift I F m) (σ : F →+* L) : QuarticLift I L m :=
  ⟨σ ∘ Q.coeff, σ ∘ Q.inverse⟩

omit [Fintype I] in
theorem QuarticLift.map_comp (Q : QuarticLift I F m) (σ : F →+* L) (τ : L →+* M) :
    (Q.map σ).map τ = Q.map (τ.comp σ) := rfl

def QuarticLift.step (Q : QuarticLift I F m) (x : I → F) := homogeneousEval Q.coeff x

def QuarticLift.certified (Q : QuarticLift I F m) (x : I → F) : Prop :=
  ∀ i, ∑ j, homogeneousEval Q.inverse x (i,j) * Q.step x j = x i ^ (m+4)

def QuarticLift.valid (Q : QuarticLift I F m) (x : I → F) : Prop :=
  x ≠ 0 ∧ ∀ n : ℕ, Q.certified (Q.step^[n] x)

variable (Q : QuarticLift I F m)

theorem QuarticLift.step_map (σ : F →+* L) (x : I → F) :
    (Q.map σ).step (σ ∘ x) = σ ∘ Q.step x := homogeneousEval_map Q.coeff σ x

theorem QuarticLift.step_scale (c : F) (x : I → F) : Q.step (c • x) = (c^4) • Q.step x :=
  homogeneousEval_scale Q.coeff c x

theorem QuarticLift.step_nonzero {x : I → F} (hx : x ≠ 0) (he : Q.certified x) :
    Q.step x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  intro hz
  apply pow_ne_zero (m+4) hi
  rw [← he i]
  simp [hz]

theorem QuarticLift.certified_scale {x : I → F} (he : Q.certified x) (c : F) :
    Q.certified (c • x) := by
  intro i
  simp only [homogeneousEval_scale,Q.step_scale,Pi.smul_apply,smul_eq_mul]
  rw [mul_pow, pow_add c m 4, ← he i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem QuarticLift.certified_map_iff (σ : F →+* L) (x : I → F) :
    (Q.map σ).certified (σ ∘ x) ↔ Q.certified x := by
  unfold QuarticLift.certified
  rw [Q.step_map]
  change (∀ i, ∑ j, homogeneousEval (σ ∘ Q.inverse) (σ ∘ x) (i,j) * (σ ∘ Q.step x) j =
      (σ ∘ x) i ^ (m+4)) ↔ _
  rw [homogeneousEval_map]
  simp only [Function.comp_apply,← map_mul,← map_sum,← map_pow,σ.injective.eq_iff]

theorem QuarticLift.iterate_map (σ : F →+* L) (x : I → F) (n : ℕ) :
    (Q.map σ).step^[n] (σ ∘ x) = σ ∘ Q.step^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Q.step_map,Function.iterate_succ_apply']

theorem QuarticLift.iterate_scale (c : F) (x : I → F) (n : ℕ) :
    Q.step^[n] (c • x) = c^(4^n) • Q.step^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Q.step_scale,Function.iterate_succ_apply',← pow_mul,
      pow_succ]

theorem QuarticLift.valid_map_iff (σ : F →+* L) (x : I → F) :
    (Q.map σ).valid (σ ∘ x) ↔ Q.valid x := by
  have hn : σ ∘ x ≠ 0 ↔ x ≠ 0 := by
    simp [Function.ne_iff]
  simp only [QuarticLift.valid,hn,Q.iterate_map,Q.certified_map_iff]

theorem QuarticLift.valid_scale {x : I → F} (hx : Q.valid x) {c : F} (hc : c ≠ 0) :
    Q.valid (c • x) := by
  refine ⟨smul_ne_zero hc hx.1,fun n => ?_⟩
  rw [Q.iterate_scale]
  exact Q.certified_scale (hx.2 n) _

theorem QuarticLift.valid_step {x : I → F} (hx : Q.valid x) : Q.valid (Q.step x) := by
  refine ⟨Q.step_nonzero hx.1 (hx.2 0),fun n => ?_⟩
  rw [← Function.iterate_succ_apply]
  exact hx.2 _

theorem QuarticLift.valid_iterate {x : I → F} (hx : Q.valid x) (n : ℕ) :
    Q.valid (Q.step^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact Q.valid_step ih

variable {A : Type*} [AddCommGroup A] {P : A → I → F}

/-- Actual equalities of coordinate vectors on the group variety. -/
def QuarticLift.represents (Q : QuarticLift I F m) (P : A → I → F) : Prop :=
  (∀ x, P x ≠ 0) ∧ (∀ x, Q.certified (P x)) ∧
    ∀ x, ∃ c : F, c ≠ 0 ∧ Q.step (P x) = c • P (2 • x)

theorem QuarticLift.orbit (h : Q.represents P) (x : A) (n : ℕ) :
    ∃ c : F, c ≠ 0 ∧ Q.step^[n] (P x) = c • P ((2^n:ℕ) • x) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,hx⟩ := ih
    obtain ⟨d,hd,hy⟩ := h.2.2 ((2^n:ℕ) • x)
    exact ⟨c^4*d, mul_ne_zero (pow_ne_zero _ hc) hd,by
      rw [Function.iterate_succ_apply', hx,Q.step_scale,hy,smul_smul,pow_succ' (2:ℕ) n,mul_smul (2:ℕ)]⟩

theorem QuarticLift.valid_of_represents (h : Q.represents P) (x : A) :
    Q.valid (P x) := by
  refine ⟨h.1 x,fun n => ?_⟩
  obtain ⟨c,_,he⟩ := Q.orbit h x n
  rw [he]
  exact Q.certified_scale (h.2.1 _) c

theorem KummerPresentation.quartic_lift [IsAlgClosed F] (H : KummerPresentation P) :
    ∃ m, ∃ Q : QuarticLift I F m, Q.represents P := by
  obtain ⟨p,hp,he⟩ := H.quartic
  obtain ⟨m,q,hq,hc⟩ := homogeneous_certificate H.closed p hp (by
    intro x
    obtain ⟨c,hn,h⟩ := he x
    rw [h]
    exact smul_ne_zero hn (H.nonzero _))
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  obtain ⟨b,hb⟩ := homogeneousEval_of_poly q hq
  refine ⟨m,⟨a,b⟩,H.nonzero,fun x i => ?_,fun x => ?_⟩
  · simpa only [QuarticLift.step,ha,hb] using hc x i
  · obtain ⟨c,hcn,hcx⟩ := he x
    exact ⟨c,hcn,(funext (ha (P x))).trans hcx⟩

end
end Bogomolov
