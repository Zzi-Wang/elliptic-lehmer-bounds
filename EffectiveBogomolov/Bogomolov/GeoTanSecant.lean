import Bogomolov.GeoTanCoordinate
import Bogomolov.GeoTanInverse

/-! Limiting directions of secants belong to the Zariski tangent
space. This gives coordinate projections with a uniform inverse
Lipschitz bound on small pieces of a possibly singular variety. -/
namespace Bogomolov
open Set Filter Topology Metric Module MvPolynomial
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {z : I → ℂ}

theorem geo_strict_eval (f : MvPolynomial I ℂ) (x : I → ℂ) :
    HasStrictFDerivAt (fun p => eval p f) (geoDeriv x f).toContinuousLinearMap x := by
  have h := (geo_analytic_eval f x).hasStrictFDerivAt
  have he : fderiv ℂ (fun p => eval p f) x = (geoDeriv x f).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := h.hasFDerivAt.comp_hasDerivAt_of_eq _ (geo_curve_line x v 0) (by simp)
    have hh := hv.unique (geo_curve_eval (geo_curve_line x v 0) f)
    simp only [zero_smul,add_zero] at hh
    exact hh
  rwa [he] at h

def geoSecant (p : (I → ℂ) × (I → ℂ)) := (‖p.1-p.2‖⁻¹ : ℝ) • (p.1-p.2)

theorem geoSecant_norm {p : (I → ℂ) × (I → ℂ)} (hp : p.1 ≠ p.2) :
    ‖geoSecant p‖ = 1 := by
  rw [geoSecant,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))

theorem geoSecant_zero {p : ℕ → (I → ℂ) × (I → ℂ)}
    (hp : Tendsto p atTop (𝓝 (z,z))) (hne : ∀ n, (p n).1 ≠ (p n).2)
    {v : I → ℂ} (hv : Tendsto (geoSecant ∘ p) atTop (𝓝 v))
    {f : MvPolynomial I ℂ} (hf : ∀ n, eval (p n).1 f = eval (p n).2 f) :
    geoDeriv z f v = 0 := by
  let D := (geoDeriv z f).toContinuousLinearMap
  have ht := (D.continuous.continuousAt (x := v)).tendsto.comp hv
  suffices Tendsto (D ∘ geoSecant ∘ p) atTop (𝓝 0) from tendsto_nhds_unique ht this
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp.eventually ((geo_strict_eval f z).isLittleO.bound (half_pos hε))]
    with n hn
  rw [hf n,sub_self,zero_sub,norm_neg] at hn
  let t := (p n).1 - (p n).2
  have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
  rw [Function.comp_apply,Function.comp_apply,dist_zero_right,geoSecant]
  change ‖(D.restrictScalars ℝ) ((‖t‖⁻¹ : ℝ) • t)‖ < _
  rw [map_smul,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_lt_iff₀ ht0]
  exact hn.trans_lt (by rw [mul_comm ‖t‖]; exact mul_lt_mul_of_pos_right (half_lt_self hε) ht0)

def geoSliceSet (U : Ideal (MvPolynomial I ℂ)) (i : I) (a : ℂ) :=
  {x : I → ℂ | x i = a ∧ ∀ f ∈ U, eval x f = 0}

theorem geo_secant_projection {U : Ideal (MvPolynomial I ℂ)} {i : I} (a : ℂ)
    {j : J → I} {K : ℝ}
    (hj : ∀ v ∈ geoSlice (geoAffineTangent U z) i, ‖v‖ ≤ K * ‖v ∘ j‖) :
    ∀ᶠ p in 𝓝 (z,z), p.1 ∈ geoSliceSet U i a → p.2 ∈ geoSliceSet U i a →
      dist p.1 p.2 ≤ (2*K) * dist (p.1 ∘ j) (p.2 ∘ j) := by
  by_contra hn
  have hb := Filter.not_eventually.mp hn
  obtain ⟨p,hp,hp'⟩ := frequently_iff_seq_forall.mp hb
  push Not at hp'
  have hne (n) : (p n).1 ≠ (p n).2 := by
    intro he
    have h := (hp' n).2.2
    rw [he,dist_self,dist_self,mul_zero] at h
    exact lt_irrefl _ h
  have _ := FiniteDimensional.proper_real (I → ℂ)
  have hs (n) : geoSecant (p n) ∈ sphere (0 : I → ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,geoSecant_norm (hne n)]
  obtain ⟨v,hv,φ,hφ,hv'⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  rw [mem_sphere,dist_zero_right] at hv
  have hd := hp.comp hφ.tendsto_atTop
  have ht : v ∈ geoSlice (geoAffineTangent U z) i := by
    refine ⟨geoAffineTangent_iff.mpr (fun f hf => geoSecant_zero hd (fun n => hne (φ n))
      hv' (fun n => ((hp' (φ n)).1.2 _ hf).trans ((hp' (φ n)).2.1.2 _ hf).symm)),?_⟩
    change v i = 0
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hv' i)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,geoSecant,Pi.smul_apply,Pi.sub_apply,
        (hp' (φ n)).1.1,(hp' (φ n)).2.1.1,sub_self,smul_zero])
  have hlim : Tendsto (fun n => geoSecant (p (φ n)) ∘ j) atTop (𝓝 (v ∘ j)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp hv' (j k)
  have hh : 2 * K * ‖v ∘ j‖ ≤ 1 := by
    apply le_of_tendsto (hlim.norm.const_mul (2*K))
    refine Eventually.of_forall fun n => ?_
    let t := p (φ n)
    have ht : 0 < ‖t.1 - t.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne (φ n)))
    change 2 * K * ‖(‖t.1-t.2‖⁻¹ : ℝ) • ((t.1 ∘ j) - (t.2 ∘ j))‖ ≤ 1
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,mul_left_comm,inv_mul_le_iff₀ ht,mul_one]
    have h := (hp' (φ n)).2.2
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.le
  linarith [hj _ ht]

end
end Bogomolov