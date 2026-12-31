import Bogomolov.MetricPatch
import Bogomolov.ArithOrbitDegree

/-! A base-point-free family of degree d, with the original coordinates
kept as one more Segre factor. This is a closed embedding and its
degree on any subvariety is multiplied by (d+1)^r. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] {d : ℕ} {P : A → I → F}
    (p : J → MvPolynomial I F)

def metricGraph (P : A → I → F) (p : J → MvPolynomial I F) (x : A) :=
  boxCoords (P x) (formsEval p (P x))

def metricGraphForms (i : I × J) := X i.1 * p i.2

theorem metricGraphForms_eval (z : I → F) :
    formsEval (metricGraphForms p) z = boxCoords z (formsEval p z) := by
  ext; simp [formsEval,metricGraphForms,boxCoords]

theorem metricGraph_ne (hn : ∀ x, P x ≠ 0) (h : ∀ x, formsEval p (P x) ≠ 0) (x : A) :
    metricGraph P p x ≠ 0 := boxCoords_ne (hn _) (h _)

theorem metricGraph_separates
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y)
    (hn : ∀ x, P x ≠ 0) (h : ∀ x, formsEval p (P x) ≠ 0) :
    ∀ x y c, c ≠ (0:F) → metricGraph P p x = c • metricGraph P p y → x = y := by
  intro x y c hc he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (h x)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
  have hh (k : I) : P x k * formsEval p (P x) j = c * (P y k * formsEval p (P y) j) :=
    congrFun he (k,j)
  have h' : P x i * formsEval p (P x) j ≠ 0 := mul_ne_zero hi hj
  rw [hh] at h'
  have h₁ := right_ne_zero_of_mul (right_ne_zero_of_mul h')
  apply hs x y (c * formsEval p (P y) j / formsEval p (P x) j) (div_ne_zero (mul_ne_zero hc h₁) hj)
  funext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj,hh]
  ring

variable (hp : ∀ j, (p j).IsHomogeneous d) (h : ∀ x, formsEval p (P x) ≠ 0)

include hp in
theorem metricGraphForms_degree (i : I × J) :
    (metricGraphForms p i).IsHomogeneous (1+d) := (isHomogeneous_X F _).mul (hp _)

include hp h in
theorem metricGraph_topology : zariski (metricGraph P p) = zariski P := by
  have h₁ : @Continuous A A (zariski P) (zariski (metricGraph P p)) id := by
    apply regular_continuous (metricGraphForms p) (metricGraphForms_degree p hp)
    exact fun x => ⟨1,one_ne_zero,by rw [one_smul]; exact metricGraphForms_eval p (P x)⟩
  have h₂ : @Continuous A A (zariski (metricGraph P p)) (zariski P) id := by
    apply chart_continuous
    intro x
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (h x)
    exact ⟨1,fun i => X (i,j),fun y => formsEval p (P y) j,
      fun _ => isHomogeneous_X _ _, hj,fun y => by
        ext; simp [metricGraph,boxCoords,mul_comm]⟩
  exact TopologicalSpace.ext (funext fun S => propext
    ⟨continuous_def.mp h₁ S,continuous_def.mp h₂ S⟩)

include hp h in
theorem metricGraph_closed (hc : projectivelyClosed P) :
    projectivelyClosed (metricGraph P p) := by
  intro z hn hz
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hn
  let c : I → F := fun k => z (k,j)
  have hi : c i ≠ 0 := hij
  have hn' : c ≠ 0 := Function.ne_iff.mpr ⟨i,hi⟩
  let ρ : I → I × J := fun k => (k,j)
  have he (x : A) : metricGraph P p x ∘ ρ = formsEval p (P x) j • P x :=
    funext fun _ => mul_comm _ _
  obtain ⟨x,a,ha,hc'⟩ := hc c hn' (by
    rintro f ⟨⟨n,hd⟩,hf⟩
    have h' := hz (rename ρ f) ⟨⟨n,hd.rename_isHomogeneous⟩,fun y => by
      rw [eval_rename,he,hd.eval_smul,hf,mul_zero]⟩
    rw [eval_rename] at h'
    exact h')
  have heq (k : I) (l : J) :
      z (k,l) * formsEval p (P x) j = c k * formsEval p (P x) l := by
    let f := X (k,l) * rename ρ (p j) - X (k,j) * rename ρ (p l)
    have hd : f.IsHomogeneous (1+d) := ((isHomogeneous_X F _).mul
      (hp j).rename_isHomogeneous).sub ((isHomogeneous_X F _).mul (hp l).rename_isHomogeneous)
    have h' := hz f ⟨⟨_,hd⟩,fun y => by
      simp only [f,map_sub,map_mul,eval_X,eval_rename,he,(hp j).eval_smul,(hp l).eval_smul]
      unfold metricGraph boxCoords formsEval
      ring⟩
    simp only [f,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero] at h'
    change z (k,l) * eval c (p j) = c k * eval c (p l) at h'
    have hq (b : J) : eval c (p b) = a^d * formsEval p (P x) b := by
      rw [hc',(hp b).eval_smul]; rfl
    rw [hq,hq,mul_left_comm,mul_left_comm (c k)] at h'
    exact mul_left_cancel₀ (pow_ne_zero _ ha) h'
  have hj : formsEval p (P x) j ≠ 0 := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp (h x)
    intro he'
    have h' := heq i l
    rw [he',mul_zero] at h'
    exact mul_ne_zero hi hl h'.symm
  refine ⟨x,_,div_ne_zero ha hj,funext fun ⟨k,l⟩ => ?_⟩
  change z (k,l) = a / formsEval p (P x) j * (P x k * formsEval p (P x) l)
  rw [div_mul_eq_mul_div,eq_div_iff hj,heq,hc',Pi.smul_apply,smul_eq_mul,mul_assoc]


theorem metric_restrict_ideal (P : A → I → F) (S : Set A) :
    locusIdeal (fun x : S => P x) univ = locusIdeal P S := by
  unfold locusIdeal
  congr 1
  ext f
  exact and_congr_right fun _ => ⟨fun h x => h ⟨x,mem_univ _⟩,fun h x => h x.val⟩

variable [Fintype I] [Fintype J] [IsAlgClosed F]
include hp h

theorem metricGraph_saturated (hc : projectivelyClosed P) (hd : 0 < d) :
    SeriesSaturated (linearSeries P) (linearSeries (fun x => formsEval p (P x))) d := by
  obtain ⟨m,q,hq,he⟩ := homogeneous_certificate hc p hp h
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  obtain ⟨b,hb⟩ := homogeneousEval_of_poly q hq
  apply linearSeries_saturated P (m := m) hd
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    dsimp only
    rw [show (fun x => formsEval p (P x) j) =
      (fun x => homogeneousEval a (P x) j) from funext fun x => (ha (P x) j).symm]
    exact linearSeries_eval _ _
  · intro i
    have hi : (fun x => P x i)^(m+d) =
        ∑ j, (fun x => homogeneousEval b (P x) (i,j)) * (fun x => formsEval p (P x) j) := by
      funext x
      rw [Pi.pow_apply,Finset.sum_apply]
      simp only [Pi.mul_apply,hb,formsEval,he]
    rw [hi]
    exact Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul
      (linearSeries_eval _ _) (coordinate_section (fun x => formsEval p (P x)) j)

theorem metricGraph_degree (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hd : 0 < d) {S : Set A} (hs : @IsClosed _ (zariski P) S) (hne : S.Nonempty) :
    dimension (metricGraph P p) S = dimension P S ∧
      projectiveDegree (metricGraph P p) S = ((1+d:ℕ):ℤ)^dimension P S * projectiveDegree P S := by
  have : Nonempty S := hne.to_subtype
  have hsat := metricGraph_saturated p hp (P := fun x : S => P x) (fun x => h x)
    (closed_locus hc hs) hd
  have he := hsat.diagonal_degree (P := fun x : S => P x)
    (Q := fun x : S => formsEval p (P x)) (fun x => hn x)
  change dimension (fun x : S => metricGraph P p x) univ = dimension (fun x : S => P x) univ ∧
    projectiveDegree (fun x : S => metricGraph P p x) univ =
      ((1+d:ℕ):ℤ)^dimension (fun x : S => P x) univ * projectiveDegree (fun x : S => P x) univ at he
  simpa only [projectiveDegree,dimension,metric_restrict_ideal] using he

end
end Bogomolov
