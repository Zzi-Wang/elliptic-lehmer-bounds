import Bogomolov.GeoTanHomeomorph

/-! Holomorphic maps to embedded complex varieties are locally represented
by holomorphic homogeneous coordinates. The group laws preserve them by
the quadratic addition and subtraction relations. -/
namespace Bogomolov
open Set Filter MvPolynomial Module Topology
noncomputable section

variable {I A E B : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {P : A → I → ℂ}
    {f g : E → A} {a : E}

def GeoHolomorphic (P : A → I → ℂ) (f : E → A) (a : E) : Prop :=
  ∃ p : E → I → ℂ, AnalyticAt ℂ p a ∧
    ∀ᶠ z in 𝓝 a, ∃ c : ℂ, c ≠ 0 ∧ p z = c • P (f z)

theorem geo_holomorphic_const (P : A → I → ℂ) (x : A) (a : E) :
    GeoHolomorphic P (fun _ => x) a :=
  ⟨fun _ => P x,analyticAt_const,Eventually.of_forall fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩⟩

theorem GeoHolomorphic.congr (hf : GeoHolomorphic P f a) (he : f =ᶠ[𝓝 a] g) :
    GeoHolomorphic P g a := by
  obtain ⟨p,hp,he'⟩ := hf
  refine ⟨p,hp,?_⟩
  filter_upwards [he',he] with z hz hz'
  exact hz' ▸ hz

theorem GeoHolomorphic.comp {h : B → E} {b : B} (hf : GeoHolomorphic P f (h b))
    (hh : AnalyticAt ℂ h b) : GeoHolomorphic P (f ∘ h) b := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p ∘ h,hp.comp hh,hh.continuousAt.tendsto.eventually he⟩


theorem geo_analytic_coord {p : E → I → ℂ} (hp : AnalyticAt ℂ p a) (i : I) :
    AnalyticAt ℂ (fun z => p z i) a :=
  (analyticAt_pi_iff (f := fun j z => p z j)).mp hp i

theorem geoScale_analyticAt (i : I) (c : ℂ) {p : I → ℂ} (hp : p i ≠ 0) :
    AnalyticAt ℂ (geoScale i c) p :=
  (analyticAt_const.fun_div (geo_analytic_coord (p := id) analyticAt_id i) hp).fun_smul
    analyticAt_id

theorem GeoHolomorphic.normalized (hf : GeoHolomorphic P f a) (c : ℂ)
    {i : I} (hi : P (f a) i ≠ 0) :
    AnalyticAt ℂ (fun z => geoScale i c (P (f z))) a := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := he.self_of_nhds
  have hn : p a i ≠ 0 := by
    rw [hb',Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hb hi
  refine ((geoScale_analyticAt i c hn).comp hp).congr ?_
  filter_upwards [he] with z hz
  obtain ⟨d,hd,hd'⟩ := hz
  rw [Function.comp_apply,hd',geoScale_smul _ _ _ hd]

variable [AddCommGroup A] (H : KummerPresentation P)

theorem GeoHolomorphic.continuousAt (hf : GeoHolomorphic P f a) :
    @ContinuousAt E A _ (geoTopology H) f a := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := he.self_of_nhds
  exact geo_tendsto_scaled H hp.continuousAt he hb hb'

include H in
theorem GeoHolomorphic.split
    (h : GeoHolomorphic (segreSquare P) (fun u => (f u,g u)) a) :
    GeoHolomorphic P f a ∧ GeoHolomorphic P g a := by
  obtain ⟨p,hp,he⟩ := h
  let i := H.entry (f a)
  let j := H.entry (g a)
  have hn : p a (i,j) ≠ 0 := by
    obtain ⟨c,hc,he'⟩ := he.self_of_nhds
    rw [he',Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc (mul_ne_zero (H.entry_ne _) (H.entry_ne _))
  have hv := (geo_analytic_coord hp (i,j)).continuousAt.eventually_ne hn
  constructor
  · refine ⟨fun z k => p z (k,j),analyticAt_pi_iff.mpr (fun k => geo_analytic_coord hp (k,j)),?_⟩
    filter_upwards [he,hv] with z hz hv'
    obtain ⟨c,hc,he'⟩ := hz
    have he'' (k : I × I) : p z k = c * (P (f z) k.1 * P (g z) k.2) := congrFun he' k
    rw [he''] at hv'
    refine ⟨c * P (g z) j,mul_ne_zero hc
      (right_ne_zero_of_mul (right_ne_zero_of_mul hv')),?_⟩
    funext k
    rw [he'',Pi.smul_apply,smul_eq_mul]
    ring
  · refine ⟨fun z k => p z (i,k),analyticAt_pi_iff.mpr (fun k => geo_analytic_coord hp (i,k)),?_⟩
    filter_upwards [he,hv] with z hz hv'
    obtain ⟨c,hc,he'⟩ := hz
    have he'' (k : I × I) : p z k = c * (P (f z) k.1 * P (g z) k.2) := congrFun he' k
    rw [he''] at hv'
    refine ⟨c * P (f z) i,mul_ne_zero hc
      (left_ne_zero_of_mul (right_ne_zero_of_mul hv')),?_⟩
    funext k
    exact (he'' (i,k)).trans (mul_assoc _ _ _).symm

include H in
theorem GeoHolomorphic.sum_diff (hf : GeoHolomorphic P f a) (hg : GeoHolomorphic P g a) :
    GeoHolomorphic (segreSquare P) (fun u => (f u + g u,f u - g u)) a := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  let r := fun (u : E) (k : I × I) => p u k.1 * q u k.2
  have hr : AnalyticAt ℂ r a := analyticAt_pi_iff.mpr fun k =>
    (geo_analytic_coord hp k.1).mul (geo_analytic_coord hq k.2)
  refine ⟨geoPoly H.forms ∘ r,(geo_analytic_poly H.forms _).comp hr,?_⟩
  filter_upwards [hp',hq'] with u hu hu'
  obtain ⟨b,hb,hb'⟩ := hu
  obtain ⟨c,hc,hc'⟩ := hu'
  obtain ⟨d,hd,hd'⟩ := H.image (f u) (g u)
  have hru : r u = (b*c) • segre P (f u) (g u) := by
    funext k
    simp only [r,hb',hc',Pi.smul_apply,smul_eq_mul,segre]
    ring
  refine ⟨(b*c)^2*d,mul_ne_zero (pow_ne_zero _ (mul_ne_zero hb hc)) hd,?_⟩
  funext k
  rw [Function.comp_apply,geoPoly,hru,(H.quadratic k).eval_smul]
  exact (congrArg ((b*c)^2 * ·) (congrFun hd' k)).trans (mul_assoc _ _ _).symm

include H in
theorem GeoHolomorphic.add (hf : GeoHolomorphic P f a) (hg : GeoHolomorphic P g a) :
    GeoHolomorphic P (fun u => f u + g u) a :=
  ((hf.sum_diff H hg).split H).1

include H in
theorem GeoHolomorphic.sub (hf : GeoHolomorphic P f a) (hg : GeoHolomorphic P g a) :
    GeoHolomorphic P (fun u => f u - g u) a :=
  ((hf.sum_diff H hg).split H).2

variable [DecidableEq I] {H : KummerPresentation P} {S : Set A} {x : A}
    (C : GeoChart H S x)

theorem GeoChart.point_holomorphic : GeoHolomorphic P C.pointMap 0 :=
  ⟨C.param,C.param_analytic,C.point_rep⟩

theorem GeoChart.vector_holomorphic (hf : GeoHolomorphic P f a)
    (hi : P (f a) (H.entry x) ≠ 0) : AnalyticAt ℂ (C.vectorMap ∘ f) a :=
  (C.coord.toContinuousLinearMap.analyticAt _).comp (hf.normalized _ hi)

end
end Bogomolov
