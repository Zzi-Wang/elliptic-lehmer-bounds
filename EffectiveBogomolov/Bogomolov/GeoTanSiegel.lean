import Bogomolov.GeoTanVeroneseAnalytic

/-! A local Siegel estimate. At the centre of one fixed smaller ball
only (n+1)^g vectors are needed in degree n. A form annihilating
these vectors is uniformly smaller than its global maximum. -/
namespace Bogomolov
open Set Filter Module Topology Metric
noncomputable section
variable {I A E ι : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι]
    {P : A → I → ℂ} {f : E → A} {a : E} (b : Basis ι ℂ E)

theorem geo_siegel_factor (n : ℕ) : (2:ℝ)^n * (1/4)^(n+1) ≤ 1/2 := by
  rw [pow_succ,← mul_assoc,← mul_pow]
  calc
    (2 * (1/4) : ℝ)^n * (1/4) ≤ 1 * (1/4) := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

include b in
theorem geo_siegel_local (hf : GeoHolomorphic P f a) (hn : ∀ x, P x ≠ 0) :
    ∃ U ∈ 𝓝 a, ∀ n : ℕ, ∃ v : (ι → Fin (n+1)) → (Fin n → I) → ℂ,
      ∀ (L : ((Fin n → I) → ℂ) →L[ℂ] ℂ) (M : ℝ),
        0 ≤ M → (∀ x, geoProjectiveSize L (P x) ≤ M) → (∀ i, L (v i) = 0) →
        ∀ z ∈ U, geoProjectiveSize L (P (f z)) ≤ M/2 := by
  obtain ⟨r,q,hr,hq⟩ := hf.bounded_rep (hn _)
  refine ⟨ball a (r/4),ball_mem_nhds _ (by positivity),fun n => ?_⟩
  let F := veronese n ∘ q
  have ha (z) (hz : z ∈ ball (0:E) r) : AnalyticAt ℂ F z :=
    geo_veronese_analytic (hq z hz).1 n
  obtain ⟨p,hp⟩ := ha _ (mem_ball_self hr)
  refine ⟨geoJetBlock b p (n+1),fun L M hM hm h y hy => ?_⟩
  have hu (z) (hz : z ∈ ball (0:E) r) : ‖L (F z)‖ ≤ M * 2^n := by
    obtain ⟨_,_,ht,he⟩ := hq _ hz
    rw [show F = veronese n ∘ q from rfl,Function.comp_apply,geoProjectiveSize_rescale L (hn _) he,mul_comm]
    exact mul_le_mul (hm _) (pow_le_pow_left₀ (norm_nonneg _) ht n) (by positivity) hM
  let z := y-a
  have hz : z ∈ ball 0 (r/4) := by rwa [mem_ball_zero_iff,← dist_eq_norm]
  have hd : DifferentiableOn ℂ F (ball 0 r) := fun x hx =>
    (ha _ hx).differentiableAt.differentiableWithinAt
  have hsmall := geo_jet_schwarz b hr hp hd h hu hz
  have hz' : z ∈ ball (0:E) r := ball_subset_ball (show r/4 ≤ r by linarith) hz
  obtain ⟨_,hq',_,he⟩ := hq z hz'
  rw [show a+z = y from add_sub_cancel _ _] at he
  have hn' : 0 ≤ geoProjectiveSize L (P (f y)) := by unfold geoProjectiveSize; positivity
  rw [show F = veronese n ∘ q from rfl,Function.comp_apply,geoProjectiveSize_rescale L (hn _) he,mul_assoc] at hsmall
  exact (le_mul_of_one_le_left hn' (one_le_pow₀ hq')).trans
    (hsmall.trans ((mul_le_mul_of_nonneg_left (geo_siegel_factor n) hM).trans_eq
      (by ring)))

end
end Bogomolov