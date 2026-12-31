import Bogomolov.ArithReplication

/-! Replication in every dimension by induction through the tower
of generic pencil sections. The coefficient extension is removed by
faithful scalar extension of linear spaces. -/
namespace Bogomolov
open Module IntermediateField
open scoped TensorProduct
noncomputable section
universe v
variable {K F : Type*} {L : Type v} [Field K] [Field F] [Field L]
    [Algebra K L] [Algebra K F] {V : Submodule K L} {r C : ℕ}

theorem replication_descent
    (h : PowerReplication (scalarSpan F (pencilInclude K F L) V) r C) :
    PowerReplication V r C := by
  intro n hn p hp M hM m hm k hk
  let f := pencilInclude K F L
  have h₁ : scalarSpan F f M ≤ (scalarSpan F f V)^p := by
    rw [← scalarSpan_pow]
    exact Submodule.span_mono (Set.image_mono hM)
  have he := h n hn p hp (scalarSpan F f M) h₁ m hm k hk
  unfold f at he
  rw [← scalarSpan_pow,← scalarSpan_pow,← scalarSpan_mul,pencilInclude_rank,pencilInclude_rank] at he
  exact he

variable [Algebra F L] [IsScalarTower K F L]

theorem replication_from_pencil (hv : V.FG)
    {x y : L} {N : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (hp : PencilRegular 1 V x y N) {u : F} (hxy : u • x = y)
    (ht : Transcendental K u) (hf : PencilFractions K u)
    (h : PowerReplication (restrictSeries F V) r C) :
    ∃ B, PowerReplication V (r+1) B := by
  let f := pencilInclude K F L
  let e := pencilEval K F L
  let A := scalarSpan F f V
  let g := pencilEquation u f x y
  have := parameterTensor_domain L ht hf
  have hg : g ≠ 0 := parameterEquation_ne ht hx' y
  have hg' : g ∈ A :=
    Submodule.sub_mem _ (Submodule.smul_mem _ u (scalarSpan_mem _ _ hx)) (scalarSpan_mem _ _ hy)
  have he : e g = 0 := pencilEquation_zero f e (pencilEval_include K F L) hxy
  have hk : SliceKernel A e g N := by
    intro n hn
    have hh := pencil_kernel f e (pencilEval_include K F L) hxy hf hp hx hy 0 hn
    simp only [biSpace,pow_zero,one_mul,scalarSpan_pow] at hh
    exact hh
  have h' : PowerReplication (A.map e.toLinearMap) r C := by
    unfold A
    rw [scalarSpan_map _ _ _ (pencilEval_include K F L)]
    exact h
  have H := replication_step (scalarSpan_fg F f hv) hg hg' he hk h'
  exact ⟨_,replication_descent H⟩

def lowerReplication (L : Type v) [Field L] (r : ℕ) : Prop :=
  ∀ {E : Type v} [Field E] [Infinite E] [Algebra E L] {U : Submodule E L},
    U.FG → PowerOrder U r → ∃ C, PowerReplication U r C

theorem replication_successor [Infinite K] (hv : V.FG)
    (h : PowerOrder V (r+1)) (ih : lowerReplication L r) :
    ∃ C, PowerReplication V (r+1) C := by
  obtain ⟨x,hx,y,hy,N,hx',hp,ht⟩ := h.pencil hv
  let t := y/x
  have : Infinite K⟮t⟯ := Infinite.of_injective (algebraMap K K⟮t⟯) (algebraMap K K⟮t⟯).injective
  have he : pencilGen K t • x = y := by
    rw [Algebra.smul_def,IntermediateField.algebraMap_apply]
    exact div_mul_cancel₀ _ hx'
  obtain ⟨C,hC⟩ := ih (restrictSeries_fg K⟮t⟯ hv) (h.restrict hv hx hy hx' hp ht)
  exact replication_from_pencil hv hx hy hx' hp he (pencilGen_transcendental ht)
    (pencilGen_fraction _) hC

theorem replication_same (L : Type v) [Field L] (r : ℕ) : lowerReplication L r := by
  induction r with
  | zero => exact fun hv h => replication_zero hv h
  | succ r ih => exact fun hv h => replication_successor hv h ih

theorem power_replication [Infinite K] (hv : V.FG) (h : PowerOrder V r) :
    ∃ C, PowerReplication V r C := by
  cases r with
  | zero => exact replication_zero hv h
  | succ r => exact replication_successor hv h (replication_same L r)

end
end Bogomolov
