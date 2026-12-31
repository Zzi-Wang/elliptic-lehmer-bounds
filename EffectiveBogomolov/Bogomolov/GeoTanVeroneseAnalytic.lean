import Bogomolov.GeoTanJetSchwarz
import Bogomolov.GeoTanHolomorphic

/-! Local homogeneous coordinates with controlled norm, and the
projectively invariant size of a Veronese linear form. -/
namespace Bogomolov
open Set Filter Module Topology Metric
noncomputable section
variable {I A E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : A → I → ℂ} {f : E → A} {a : E}

theorem GeoHolomorphic.bounded_rep (hf : GeoHolomorphic P f a)
    (hn : P (f a) ≠ 0) :
    ∃ (r : ℝ) (q : E → I → ℂ), 0 < r ∧ ∀ z ∈ ball (0:E) r,
      AnalyticAt ℂ q z ∧ 1 ≤ ‖q z‖ ∧ ‖q z‖ ≤ 2 ∧
        ∃ c : ℂ, c ≠ 0 ∧ q z = c • P (f (a+z)) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨c,hc,hc'⟩ := he.self_of_nhds
  have hpa : 0 < ‖p a‖ := norm_pos_iff.mpr (hc'.symm ▸ smul_ne_zero hc hn)
  let b := 3/2 / ‖p a‖
  have hb : 0 < b := by unfold b; positivity
  let q := fun z => (b : ℂ) • p (a+z)
  have hq : AnalyticAt ℂ q 0 := (hp.comp_of_eq
    (show AnalyticAt ℂ (fun z => a+z) 0 from analyticAt_const.fun_add analyticAt_id)
    (add_zero a)).fun_const_smul
  have h0 : ‖q 0‖ = 3/2 := by
    unfold q
    rw [add_zero,norm_smul,Complex.norm_of_nonneg hb.le]
    exact div_mul_cancel₀ _ hpa.ne'
  have h' : ∀ᶠ z in 𝓝 (0:E), 1 < ‖q z‖ ∧ ‖q z‖ < 2 :=
    hq.continuousAt.norm.tendsto (Ioo_mem_nhds (by rw [h0]; norm_num) (by rw [h0]; norm_num))
  have ht : Tendsto (fun z => a+z) (𝓝 0) (𝓝 a) := by
    simpa using ((show Continuous (fun z => a+z) by fun_prop).continuousAt
      (x := (0:E))).tendsto
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (hq.eventually_analyticAt.and (h'.and (ht.eventually he)))
  refine ⟨r,q,hr,fun z hz => ?_⟩
  obtain ⟨ha,⟨hl,hu⟩,d,hd,hd'⟩ := h hz
  refine ⟨ha,hl.le,hu.le,b*d,mul_ne_zero (by exact_mod_cast hb.ne') hd,?_⟩
  unfold q
  rw [hd',smul_smul]

theorem geo_veronese_analytic {p : E → I → ℂ} (hp : AnalyticAt ℂ p a) (n : ℕ) :
    AnalyticAt ℂ (veronese n ∘ p) a := by
  refine (analyticAt_pi_iff (f := fun u z => veronese n (p z) u)).mpr fun u => ?_
  exact Finset.analyticAt_fun_prod (f := fun i z => p z (u i)) _
    (fun i _ => geo_analytic_coord hp _)

theorem geo_veronese_norm (n : ℕ) (p : I → ℂ) : ‖veronese n p‖ ≤ ‖p‖^n := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  rw [veronese,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm p (u i))).trans_eq
    (by simp)

omit [Fintype I] in
theorem geo_veronese_smul (n : ℕ) (p : I → ℂ) (c : ℂ) :
    veronese n (c • p) = c^n • veronese n p := by
  ext1 u
  simp [veronese,Pi.smul_apply,Finset.prod_mul_distrib]

variable {n : ℕ} (L : ((Fin n → I) → ℂ) →L[ℂ] ℂ)

def geoProjectiveSize (p : I → ℂ) := ‖L (veronese n p)‖ / ‖p‖^n

theorem geoProjectiveSize_bound {p : I → ℂ} (hp : p ≠ 0) :
    geoProjectiveSize L p ≤ ‖L‖ :=
  (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hp) _)).mpr
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (geo_veronese_norm n p) (norm_nonneg _)))

theorem geoProjectiveSize_rescale {p q : I → ℂ} (hp : p ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ q = c • p) :
    ‖L (veronese n q)‖ = ‖q‖^n * geoProjectiveSize L p := by
  obtain ⟨c,_,rfl⟩ := h
  rw [geoProjectiveSize,geo_veronese_smul,map_smul,norm_smul,norm_pow,norm_smul,mul_pow,
    mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))]

end
end Bogomolov