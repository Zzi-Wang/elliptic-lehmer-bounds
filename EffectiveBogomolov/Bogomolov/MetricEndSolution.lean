import Bogomolov.GeoTanExtendEnd
import Bogomolov.MetricProductGreen

/-! Equations of an endomorphism graph continue to determine the
second point uniquely over every extension field. We retain the
coordinate normalization to distinguish vectors on the same ray. -/

open Set Filter Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F G L Y : Type*} [Field F] [Field G] [Field L]

def metricSolution (Q : A → J → F) (σ : F →+* G) (x : J → G) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ equations Q, eval x (MvPolynomial.map σ p) = 0

theorem metricSolution.map_iff {Q : A → J → F} {σ : F →+* G} {x : J → G} (τ : G →+* L) :
    metricSolution Q (τ.comp σ) (τ ∘ x) ↔ metricSolution Q σ x := by
  have hx : τ ∘ x ≠ 0 ↔ x ≠ 0 := by
    simp only [Function.ne_iff,Function.comp_apply,Pi.zero_apply,map_ne_zero_iff _ τ.injective]
  have he (p : MvPolynomial J F) :
      eval (τ ∘ x) (MvPolynomial.map (τ.comp σ) p) =
        τ (eval x (MvPolynomial.map σ p)) := by
    rw [eval₂_comp,eval₂_eq_eval_map,MvPolynomial.map_map]
  simp only [metricSolution,hx,he,map_eq_zero_iff _ τ.injective]

theorem metricSolution.scale {Q : A → J → F} {σ : F →+* G} {x : J → G}
    (hx : metricSolution Q σ x) {c : G} (hc : c ≠ 0) : metricSolution Q σ (c • x) := by
  refine ⟨smul_ne_zero hc hx.1,fun p hp => ?_⟩
  obtain ⟨d,hd⟩ := hp.1
  rw [(hd.map σ).eval_smul,hx.2 p hp,mul_zero]

variable [AddCommGroup A] {P : A → I → F} (u : GeoAlgebraicEnd P)

def metricEndGraph (u : GeoAlgebraicEnd P) := fun a : u.toAddMonoidHom.graph => segreSquare P a

def MetricEndSolution (σ : F →+* G) (x y : I → G) : Prop :=
  metricSolution P σ x ∧ metricSolution P σ y ∧ metricSolution (metricEndGraph u) σ (boxCoords x y)

variable {u} {σ : F →+* G} {x y z : I → G}

theorem MetricEndSolution.map_iff (τ : G →+* L) :
    MetricEndSolution u (τ.comp σ) (τ ∘ x) (τ ∘ y) ↔ MetricEndSolution u σ x y := by
  rw [MetricEndSolution,MetricEndSolution,← boxCoords_map]
  simp only [metricSolution.map_iff]

theorem MetricEndSolution.scale (h : MetricEndSolution u σ x y)
    {a b : G} (ha : a ≠ 0) (hb : b ≠ 0) : MetricEndSolution u σ (a • x) (b • y) := by
  refine ⟨h.1.scale ha,h.2.1.scale hb,?_⟩
  rw [boxCoords_scale]
  exact h.2.2.scale (mul_ne_zero ha hb)

variable [Finite I] (H : KummerPresentation P) {l : Ultrafilter Y}
    (B : GeoExtension σ l)

theorem MetricEndSolution.over (h : MetricEndSolution u σ x y)
    {a b : B.points H} {c d : G} (hc : c ≠ 0) (hd : d ≠ 0)
    (hx : x = c • B.coords H a) (hy : y = d • B.coords H b) :
    Germ.map u.toAddMonoidHom a.val = b.val := by
  apply (B.relation_graph H u.closed a b).mp
  rw [GeoExtension.relation,geo_scalar_closure (B.embedPair_coords H)]
  intro p hp
  obtain ⟨n,hn⟩ := hp.1
  have he := h.2.2.2 p hp
  rw [hx,hy,boxCoords_scale,(hn.map σ).eval_smul,mul_eq_zero,
    or_iff_right (pow_ne_zero n (mul_ne_zero hc hd))] at he
  exact he

include H in
theorem MetricEndSolution.unique [IsAlgClosed F] (h : MetricEndSolution u σ x y)
    (h' : MetricEndSolution u σ x z) {i : I} (hy : y i = 1) (hz : z i = 1) : y = z := by
  let E := geoExtension σ
  obtain ⟨a,c,hc,hx⟩ := E.representative H x h.1.1 h.1.2
  obtain ⟨b,d,hd,hy'⟩ := E.representative H y h.2.1.1 h.2.1.2
  obtain ⟨b',d',hd',hz'⟩ := E.representative H z h'.2.1.1 h'.2.1.2
  have he : b = b' := Subtype.ext ((h.over H E hc hd hx hy').symm.trans
    (h'.over H E hc hd' hx hz'))
  subst b'
  rw [hy',Pi.smul_apply,smul_eq_mul] at hy
  rw [hz',Pi.smul_apply,smul_eq_mul] at hz
  have hne : E.coords H b i ≠ 0 := right_ne_zero_of_mul (hy.trans_ne one_ne_zero)
  rw [hy',hz',mul_right_cancel₀ hne (hy.trans hz.symm)]

end
end Bogomolov
