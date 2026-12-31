import SchemeBridge.ClassComparison
open CategoryTheory AlgebraicGeometry Stacks.Picard Bogomolov Module MeasureTheory
open scoped MonObj TensorProduct RealInnerProductSpace
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] (L : Polarization A) (Z : Subvar A.left)
variable {E X I B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype I] [Fintype B] [DecidableEq B]
    {V : Type*} [Nonempty V]
    (M : V → TorusSample E X I B) (J : V → E ≃ₗᵢ[ℝ] E) (R : V → PicQ A →+ Module.End ℝ E)
open Filter Topology Set

/-- Rational Picard approximation of an entire spectral band, simultaneously
at the embeddings. The cycle formula and the volume pencil formula are the
geometric inputs for this implication. -/
theorem spectral_approx_of_cycle_formula
    (hJ : ∀ v u, J v (J v u) = -u) (hplanes : ∀ v, (M v).complexPlanes (J v))
    (hs : ∀ v c, (R v c).IsSymmetric)
    (h0 : ∀ v, R v ((1:ℚ) ⊗ₜ[ℤ] L.pic) = 1)
    (hinv : ∀ v c, R v (evenPart A c) = R v c)
    (hpush : ∀ v, CycleFormula L Z (M v) (J v) (R v))
    (hr : 0 < dim Z.val.subscheme) (hD : 0 < integralDegree L Z)
    (hk : ∀ v u, (M v).mean u = 0 → u = 0)
    (a : ℕ → ℝ)
    (hdet : ∀ v (m : ℕ), ((m:ℝ) • (1 : Module.End ℝ E) + R v (meanBundle L Z)).det = a m ^ 2)
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ q : Fin n → ℝ, (∀ i, 0 < q i) ∧ (∀ i, q i ≤ 1) ∧
      (∑ i, q i = (Fintype.card B : ℝ)) ∧
      (∀ v, MeanDiagonal ((M v).frame hn) (M v).ρ (M v).T q) ∧
      ∀ i, ∃ D : ℕ → PicQ A,
        (∀ m, Faltings.IsEvenClass K A (D m)) ∧
        (∀ m v x, x ≠ 0 → 0 < ⟪x,R v (D m) x⟫ ∧
          0 < ⟪x,R v (powerClass L Z 0 - D m) x⟫) ∧
        ∀ v j, Tendsto (fun m => R v (D m) ((M v).frame hn j)) atTop
          (𝓝 (if q j = q i then (M v).frame hn j else 0)) := by
  have powers (v : V) := power_operator L Z (M v) (J v) (R v) (hJ v) (hplanes v)
    (hs v) (h0 v) (hinv v) (hpush v) hr hD
  have hmean (v : V) : R v (meanBundle L Z) = (M v).mean := by
    simpa only [power_one,pow_one] using powers v 1
  simp_rw [hmean] at hdet
  let v₀ := Classical.arbitrary V
  let q := (M v₀).frequencies hn
  have he (v : V) : (M v).frequencies hn = q :=
    (M v).frequencies_eq hn (M v₀)
      (charpoly_of_volumes fun m => (hdet v m).trans (hdet v₀ m).symm)
  have hq (v : V) (j : Fin n) :
      (M v).mean ((M v).frame hn j) = q j • (M v).frame hn j := by
    rw [(M v).mean_on_frame,he v]
  refine ⟨q,(M v₀).frequency_pos hn (hk v₀), fun i => ((M v₀).frequency_range hn i).2,
    (M v₀).frequency_sum hn,fun v => ?_,fun i => ?_⟩
  · rw [← he v]
    exact (M v).frame_diagonal hn
  · obtain ⟨N,c,b,_,_,hp,ht⟩ := simultaneous_class_approx q (powerClass L Z)
      (fun v => (M v).frame hn) (fun v => (M v).mean) R powers hq i
    refine ⟨fun m => spectralClass L Z (b m),fun m => spectral_even L Z (b m),hp,
      fun v j => ?_⟩
    have h := ht v ((M v).frame hn j)
    rw [projector_action q _ _ (hq v)] at h
    exact h

end SchemeBridge
end
