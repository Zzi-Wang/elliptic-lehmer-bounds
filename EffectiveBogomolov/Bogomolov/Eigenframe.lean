import Bogomolov.MeanProjection

/-! The real spectral theorem applied to the mean tangent operator.
The only comparison required for a common spectrum is equality of the
characteristic polynomials. -/
namespace Bogomolov
open MeasureTheory Module
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ)

def TorusSample.frequencies {n : ℕ} (hn : finrank ℝ E = n) :=
  M.mean_symmetric.eigenvalues hn

def TorusSample.frame {n : ℕ} (hn : finrank ℝ E = n) :=
  M.mean_symmetric.eigenvectorBasis hn

theorem TorusSample.mean_on_frame {n : ℕ} (hn : finrank ℝ E = n) (i : Fin n) :
    M.mean (M.frame hn i) = M.frequencies hn i • M.frame hn i :=
  M.mean_symmetric.apply_eigenvectorBasis hn i

theorem TorusSample.frame_diagonal {n : ℕ} (hn : finrank ℝ E = n) :
    MeanDiagonal (M.frame hn) M.ρ M.T (M.frequencies hn) := by
  intro i j
  change (∫ x, ∑ k, ⟪M.frame hn i,M.T x k⟫ * ⟪M.frame hn j,M.T x k⟫ ∂M.ρ) = _
  rw [← M.mean_inner,M.mean_on_frame,real_inner_smul_right,
    orthonormal_iff_ite.mp (M.frame hn).orthonormal i j]
  split <;> simp_all

theorem TorusSample.frequency_inner {n : ℕ} (hn : finrank ℝ E = n) (i : Fin n) :
    ⟪M.frame hn i,M.mean (M.frame hn i)⟫ = M.frequencies hn i := by
  rw [M.mean_on_frame,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (M.frame hn).norm_eq_one, one_pow,mul_one]

theorem TorusSample.frequency_range {n : ℕ} (hn : finrank ℝ E = n) (i : Fin n) :
    0 ≤ M.frequencies hn i ∧ M.frequencies hn i ≤ 1 := by
  have h := M.mean_range (M.frame hn i)
  rwa [M.frequency_inner,(M.frame hn).norm_eq_one,one_pow] at h

theorem TorusSample.frequency_sum {n : ℕ} (hn : finrank ℝ E = n) :
    ∑ i, M.frequencies hn i = (Fintype.card κ : ℝ) := by
  have h : Fintype.card ι = n := (finrank_eq_card_basis M.b.toBasis).symm.trans hn
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq h
  have he := M.mean_trace ((M.frame hn).reindex e.symm)
  rw [← e.sum_comp]
  simpa only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,M.frequency_inner] using he

theorem TorusSample.frequency_pos {n : ℕ} (hn : finrank ℝ E = n)
    (hker : ∀ u, M.mean u = 0 → u = 0) (i : Fin n) :
    0 < M.frequencies hn i := by
  refine lt_of_le_of_ne (M.frequency_range hn i).1 ?_
  intro he
  have hz := hker (M.frame hn i) (by rw [M.mean_on_frame,← he,zero_smul])
  have hh := (M.frame hn).norm_eq_one i
  simp [hz] at hh

theorem TorusSample.full_tangent [TopologicalSpace X] [M.ρ.IsOpenPosMeasure]
    (hc : ∀ u : E, Continuous fun x => ∑ k, ⟪u,M.T x k⟫^2)
    (hs : Submodule.span ℝ (Set.range (fun p : X × κ => M.T p.1 p.2)) = ⊤)
    (u : E) (hu : M.mean u = 0) : u = 0 := by
  have hz := (M.mean_kernel u).mp hu
  have he : (fun x => ∑ k, ⟪u,M.T x k⟫^2) = fun _ => (0:ℝ) := by
    apply (Continuous.ae_eq_iff_eq M.ρ (hc u) continuous_const).mp
    filter_upwards [hz] with x hx
    simp [hx]
  have hsub : Submodule.span ℝ (Set.range (fun p : X × κ => M.T p.1 p.2)) ≤
      LinearMap.ker (innerSL ℝ u).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x,k⟩,rfl⟩
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ⟪u,M.T x i⟫)).mp (congrFun he x)
    exact LinearMap.mem_ker.mpr (sq_eq_zero_iff.mp (hh k (Finset.mem_univ _)))
  rw [hs] at hsub
  have hu' : ⟪u,u⟫ = 0 := hsub (show u ∈ (⊤ : Submodule ℝ E) from trivial)
  exact inner_self_eq_zero.mp hu'

theorem TorusSample.frequencies_eq {n : ℕ} (hn : finrank ℝ E = n)
    (N : TorusSample E X ι κ) (h : M.mean.charpoly = N.mean.charpoly) :
    M.frequencies hn = N.frequencies hn :=
  (M.mean_symmetric.eigenvalues_eq_eigenvalues_iff hn N.mean_symmetric hn).mpr h

theorem simultaneous_frames [Nonempty V] (N : V → TorusSample E X ι κ)
    {n : ℕ} (hn : finrank ℝ E = n) (hk : ∀ v u, (N v).mean u = 0 → u = 0)
    (h : ∀ v w, (N v).mean.charpoly = (N w).mean.charpoly) :
    ∃ q : Fin n → ℝ, (∀ i, 0 < q i) ∧ (∀ i, q i ≤ 1) ∧
      (∑ i, q i = (Fintype.card κ : ℝ)) ∧
      ∀ v, MeanDiagonal ((N v).frame hn) (N v).ρ (N v).T q := by
  let v := Classical.arbitrary V
  refine ⟨(N v).frequencies hn,(N v).frequency_pos hn (hk v),
    fun i => ((N v).frequency_range hn i).2,(N v).frequency_sum hn,fun w => ?_⟩
  rw [(N v).frequencies_eq hn (N w) (h v w)]
  exact (N w).frame_diagonal hn

end
end Bogomolov
