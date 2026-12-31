import Bogomolov.GeoTanJetBlock
import Mathlib.Analysis.Complex.Schwarz

/-! A high-order vector jet estimate. A linear form annihilating
the finitely many Taylor blocks has a uniform Schwarz bound on the
smaller ball. -/
namespace Bogomolov
open Set Filter Module Topology Metric Asymptotics
noncomputable section
variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : Basis ι ℂ E) {n : ℕ} {p : FormalMultilinearSeries ℂ E F}
    {f : E → F} {L : F →L[ℂ] ℂ}

theorem geo_jet_bigO (hf : HasFPowerSeriesAt f p 0)
    (h : ∀ i, L (geoJetBlock b p n i) = 0) :
    (fun x => L (f x)) =O[𝓝 0] fun x => ‖x‖^n := by
  have hsub : Submodule.span ℂ (range (geoJetBlock b p n)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hz (x : E) : L (p.partialSum n x) = 0 := hsub (geo_jet_mem b p x n)
  have h₁ := hf.isBigO_sub_partialSum_pow n
  simpa only [map_sub,hz,sub_zero,zero_add] using (L.isBigO_comp _ _).trans h₁

theorem geo_jet_schwarz {r M : ℝ} (hr : 0 < r)
    (hf : HasFPowerSeriesAt f p 0) (hd : DifferentiableOn ℂ f (ball 0 r))
    (h : ∀ i, L (geoJetBlock b p (n+1) i) = 0)
    (hM : ∀ x ∈ ball (0:E) r, ‖L (f x)‖ ≤ M)
    {x : E} (hx : x ∈ ball (0:E) (r/4)) :
    ‖L (f x)‖ ≤ M * (1/4)^(n+1) := by
  let g := fun x => L (f x)
  have ho := geo_jet_bigO b hf h
  have h0 : g 0 = 0 := ho.eq_zero_imp.self_of_nhds (by simp)
  have ho' : (fun y => g y - g 0) =o[𝓝 0] fun y => ‖y-(0:E)‖ ^ n := by
    have hl : (fun y : E => ‖y‖^(n+1)) =o[𝓝 0] fun y => ‖y‖^n := by
      simpa only [sub_zero] using isLittleO_pow_sub_pow_sub (0:E) (Nat.lt_succ_self n)
    simpa only [h0,sub_zero] using ho.trans_isLittleO hl
  have hd' : DifferentiableOn ℂ g (ball 0 r) := L.differentiable.comp_differentiableOn hd
  have hm : MapsTo g (ball 0 r) (closedBall (g 0) M) := by
    intro x hx
    rw [h0,mem_closedBall_zero_iff]
    exact hM x hx
  have hr' : dist x 0 < r/4 := hx
  have hg := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd' hm ho'
    (show x ∈ ball 0 r from lt_of_lt_of_le hr' (by linarith))
  rw [h0,dist_zero_right] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg dist_nonneg hr.le) ((div_le_iff₀ hr).mpr (by linarith)) _)
    ((norm_nonneg _).trans (hM _ (mem_ball_self hr))))

end
end Bogomolov