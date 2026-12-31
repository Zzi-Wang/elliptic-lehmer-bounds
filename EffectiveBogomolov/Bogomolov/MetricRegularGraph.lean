import Bogomolov.VeroneseCharts
import Bogomolov.MetricEndSeries
import Bogomolov.MetricGraph

/-! The graph of any regular linear series on a projective model
is projectively closed. This includes graph embeddings using different
positive tensor powers in the two factors. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] [Fintype I]
    {P : A → I → F} {Q : A → J → F} {d : ℕ}

theorem metricSeries_chart (h : RegularSeries P Q d) (x : A) :
    ∃ (p : J → MvPolynomial I F) (c : A → F), (∀ j, (p j).IsHomogeneous d) ∧
      c x ≠ 0 ∧ ∀ y j, eval (P y) (p j) = c y * Q y j := by
  obtain ⟨c,hc,he⟩ := h x
  rw [← linearSeries_pow] at he
  have hf (i : J) : ∃ p : MvPolynomial I F, p.IsHomogeneous d ∧
      ∀ y, eval (P y) p = c y * Q y i := by
    obtain ⟨f,hf⟩ := section_linear _ (he i)
    obtain ⟨p,hp,hf'⟩ := dual_veronese d f
    exact ⟨p,hp,fun y => (hf' _).trans (hf y).symm⟩
  choose p hp hf' using hf
  exact ⟨p,c,hp,hc,fun y j => hf' j y⟩

theorem metricSeries_closed (h : RegularSeries P Q d)
    (hc : projectivelyClosed P) (hn : ∀ x, Q x ≠ 0) :
    projectivelyClosed (diagonalSeries Q P) := by
  intro z hz he
  obtain ⟨⟨j,i⟩,hji⟩ := Function.ne_iff.mp hz
  let ρ : I → J × I := Prod.mk j
  let v := z ∘ ρ
  have hi : v i ≠ 0 := hji
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨i,hi⟩
  have hy (x : A) : diagonalSeries Q P x ∘ ρ = Q x j • P x := rfl
  obtain ⟨x,a,ha,hx⟩ := hc v hv (by
    rintro f ⟨⟨n,hd⟩,hf⟩
    have h' := he (rename ρ f) ⟨⟨n,hd.rename_isHomogeneous⟩,fun y => by
      rw [eval_rename,hy,hd.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h'
    exact h')
  obtain ⟨p,c,hp,hc',hpc⟩ := metricSeries_chart h x
  have heq (k : I) (l : J) : z (l,k) * Q x j = v k * Q x l := by
    let f := X (l,k) * rename ρ (p j) - X (j,k) * rename ρ (p l)
    have hd : f.IsHomogeneous (1+d) := ((isHomogeneous_X F _).mul
      (hp j).rename_isHomogeneous).sub ((isHomogeneous_X F _).mul (hp l).rename_isHomogeneous)
    have h' := he f ⟨⟨_,hd⟩,fun y => by
      simp only [f,map_sub,map_mul,eval_X,eval_rename,hy,(hp j).eval_smul,(hp l).eval_smul,hpc]
      unfold diagonalSeries outerVector
      ring⟩
    simp only [f,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero] at h'
    change z (l,k) * eval v (p j) = v k * eval v (p l) at h'
    have hq (b : J) : eval v (p b) = (a^d*c x) * Q x b := by
      rw [hx,(hp b).eval_smul,hpc,mul_assoc]
    rw [hq,hq,mul_left_comm,mul_left_comm (v k)] at h'
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) hc') h'
  have hj : Q x j ≠ 0 := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp (hn x)
    intro he'
    have h' := heq i l
    rw [he',mul_zero] at h'
    exact mul_ne_zero hi hl h'.symm
  refine ⟨x,_,div_ne_zero ha hj,funext fun ⟨l,k⟩ => ?_⟩
  change z (l,k) = a / Q x j * (Q x l * P x k)
  rw [div_mul_eq_mul_div,eq_div_iff hj,heq,hx,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem metricSeries_inverse {n : ℕ} (hn : 0 < n) (hp : ∀ x, P x ≠ 0) :
    RegularSeries (seriesPower P n) P 1 := by
  cases n with
  | zero => omega
  | succ n =>
    intro x
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hp x)
    refine ⟨fun y => P y j ^ n,pow_ne_zero _ hj,fun i => ?_⟩
    have he : (fun y => P y j ^ n) * (fun y => P y i) =
        fun y => seriesPower P (n+1) y (vChart n j i) :=
      funext fun y => (congrFun (vChart_eval n (P y) j) i).symm
    rw [he,pow_one]
    exact coordinate_section _ _

variable [Fintype J]

theorem metricSeries_topology (h : RegularSeries P Q d) (hq : ∀ x, Q x ≠ 0) :
    zariski (diagonalSeries Q P) = zariski P := by
  have h₁ := (h.diagonal (RegularSeries.refl P)).continuous
  have h₂ := ((RegularSeries.refl P).pad hq).continuous
  exact TopologicalSpace.ext (funext fun S => propext
    ⟨continuous_def.mp h₁ S,continuous_def.mp h₂ S⟩)

theorem metricSeries_scaled (h : RegularSeries P Q d)
    (hc : projectivelyClosed P) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    {a b : ℕ} (hb : 0 < b) :
    projectivelyClosed (scaledDiagonal Q P a b) ∧ zariski (scaledDiagonal Q P a b) = zariski P := by
  have h' := (metricSeries_inverse hb hp).trans (h.power a)
  have hn : ∀ x, seriesPower Q a x ≠ 0 := fun x => veronese_ne _ (hq x)
  refine ⟨metricSeries_closed h' (closed_veronese hb hc) hn,?_⟩
  exact (metricSeries_topology h' hn).trans (topology_veronese hb hp)

theorem metricSeries_scaled_dimension (h : RegularSeries P Q d)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {S : Set A} (hi : @IsIrreducible A (zariski P) S) :
    dimension (scaledDiagonal Q P a b) S = dimension P S := by
  have hi' := geo_restrict_irreducible hi
  have h' := h.pull (Subtype.val : S → A)
  have h₀ := (h'.diagonal (RegularSeries.refl _)).irreducible hi'
  have hd := scaledDiagonal_dimension (P := Q ∘ (Subtype.val : S → A)) (Q := P ∘ Subtype.val)
    (fun x => hq x) (fun x => hp x) h₀ ha hb
  have he := hd.trans (h'.diagonal_dimension (fun x => hp x) (fun x => hq x) hi')
  change dimension (fun x : S => scaledDiagonal Q P a b x) univ =
    dimension (fun x : S => P x) univ at he
  simpa only [dimension,metric_restrict_ideal] using he

end
end Bogomolov
