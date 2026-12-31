import Bogomolov.GeoTanSplit

/-! Differentiating an arbitrary finite sum of point families over a
common field of germs. Each factor remains tangent to its own locus. -/
namespace Bogomolov
open Filter MvPolynomial TrivSqZeroExt Set
noncomputable section
variable {I A Y F : Type*} [Field F] [AddCommGroup A] {P : A → I → F}
    {l : Filter Y} (s : JetSection l F) (H : KummerPresentation P)

def JetSection.speed (p : Y → A) (y : Y) := velocity H (p y) (s.vector (P ∘ p) y)

variable [Finite I]

theorem JetSection.speed_const (x : A) : ∀ᶠ y in l, s.speed H (fun _ => x) y = 0 := by
  have ha : ∀ᶠ y in l, ∀ i, s.vector (fun _ => P x) y i = inl (P x i) :=
    eventually_all.mpr fun i => s.act_const _
  filter_upwards [ha] with y hy
  change velocity H x (s.vector (fun _ => P x) y) = 0
  rw [funext hy,velocity_const]

theorem JetSection.dualAdd (p q : Y → A) :
    ∀ᶠ y in l, ∃ (j : I) (a : DualNumber F), P (p y - q y) j ≠ 0 ∧ a.fst ≠ 0 ∧
      Bogomolov.dualAdd H j (s.vector (P ∘ p) y) (s.vector (P ∘ q) y) =
      a • s.vector (P ∘ (p + q)) y := by
  choose c hc he using fun y => H.image (p y) (q y)
  let Q := fun y => segre P (p y) (q y)
  have hprod : ∀ᶠ y in l, ∀ k : I × I, s.vector Q y k =
      s.vector (P ∘ p) y k.1 * s.vector (P ∘ q) y k.2 := by
    exact eventually_all.mpr fun k => s.act_mul
      (fun y => P (p y) k.1) (fun y => P (q y) k.2)
  have hpoly : ∀ᶠ y in l, ∀ k : I × I, aeval (s.vector Q y) (H.forms k) =
      s.act c y * (s.vector (P ∘ (p+q)) y k.1 * s.vector (P ∘ (p-q)) y k.2) := by
    refine eventually_all.mpr fun k => ?_
    let u := fun y => P (p y + q y) k.1
    let v := fun y => P (p y - q y) k.2
    have hv : (fun y => eval (Q y) (H.forms k)) = fun y => c y * (u y * v y) :=
      funext fun y => congrFun (he y) k
    filter_upwards [s.polynomial Q (H.forms k),s.act_mul c (u*v),s.act_mul u v]
      with y hy h₁ h₂
    rw [← hy,hv]
    change s.act (fun t => c t * (u*v) t) y = s.act c y * (s.act u y * s.act v y)
    rw [h₁,← h₂]
    rfl
  filter_upwards [hprod,hpoly] with y hp he'
  let j := H.entry (p y - q y)
  refine ⟨j,s.act c y * s.vector (P ∘ (p-q)) y j,H.entry_ne _,?_,?_⟩
  · rw [fst_mul]
    exact mul_ne_zero (hc y) (H.entry_ne _)
  · funext i
    unfold Bogomolov.dualAdd
    rw [← funext hp,he' (i,j),Pi.smul_apply,smul_eq_mul]
    dsimp only
    ring

theorem JetSection.speed_add (p q : Y → A) :
    ∀ᶠ y in l, s.speed H (p+q) y = s.speed H p y + s.speed H q y := by
  have hj (r : Y → A) := s.jet P r (fun _ => mem_univ _)
  filter_upwards [s.dualAdd H p q,hj p,hj q,hj (p+q)] with y h hp hq hr
  obtain ⟨j,a,ha,hc,he⟩ := h
  have h' := velocity_add H hp hq ha
  rw [he,← Pi.add_apply,velocity_smul H hr hc] at h'
  exact h'

theorem JetSection.speed_sub (p q : Y → A) :
    ∀ᶠ y in l, s.speed H (p-q) y = s.speed H p y - s.speed H q y := by
  filter_upwards [s.speed_add H (p-q) q] with y h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem JetSection.speed_sum {J : Type*} (t : Finset J) (p : J → Y → A) :
    ∀ᶠ y in l, s.speed H (∑ i ∈ t, p i) y = ∑ i ∈ t, s.speed H (p i) y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact s.speed_const H 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [ih,s.speed_add H (p a) (∑ i ∈ t, p i)] with y hy h
    rw [h,hy]

theorem JetSection.speed_difference_sum {J : Type*} [Fintype J] (p q : J → Y → A) :
    ∀ᶠ y in l, s.speed H (fun z => ∑ i, (p i z - q i z)) y =
      ∑ i, (s.speed H (p i) y - s.speed H (q i) y) := by
  have he : (fun z => ∑ i, (p i z - q i z)) = ∑ i, (p i - q i) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  have hall : ∀ᶠ y in l, ∀ i, s.speed H (p i - q i) y =
      s.speed H (p i) y - s.speed H (q i) y :=
    eventually_all.mpr fun _ => s.speed_sub H _ _
  filter_upwards [s.speed_sum H Finset.univ (fun i => p i - q i),hall] with y h ha
  simp only [h,ha]

end
end Bogomolov
