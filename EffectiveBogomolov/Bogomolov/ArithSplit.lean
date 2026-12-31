import Bogomolov.SelfProduct

/-! Projection formulas for the three remaining slots on a product.
The two slots on either factor already include the fixed auxiliary
powers. The arithmetic index condition on each factor is kept explicit. -/
namespace Bogomolov
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

structure SectionPairing (M : Type*) [AddCommGroup M] [Module ℝ M] where
  degree : M →ₗ[ℝ] ℝ
  ar : M →ₗ[ℝ] M →ₗ[ℝ] ℝ
  sym : ∀ a b, ar a b = ar b a

def arith_trilinear (f : M → M → M → ℝ)
    (hadd : ∀ a b c d, f (a+b) c d = f a c d + f b c d)
    (hsmul : ∀ (t : ℝ) a b c, f (t • a) b c = t * f a b c)
    (hsym : ∀ a b c, f a b c = f b a c) (hswap : ∀ a b c, f a b c = f a c b) :
    M →ₗ[ℝ] M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => {
    toFun := f a b
    map_add' := fun c d => by
      rw [hswap,hsym,hadd,hsym c,hsym d,hswap a c,hswap a d]
    map_smul' := fun t c => by
      rw [hswap,hsym,hsmul,hsym c,hswap a c];rfl })
    (fun _ _ _ => by ext; exact hadd _ _ _ _)
    (fun _ _ _ => by ext; exact hsmul _ _ _ _)
    (fun a b c => by
      ext d
      change f a (b+c) d = f a b d + f a c d
      rw [hsym,hadd,hsym b,hsym c])
    (fun t a b => by
      ext d
      change f a (t • b) d = t * f a b d
      rw [hsym,hsmul,hsym b])

variable (B : SectionPairing M)

def SectionPairing.Index : Prop := ∀ x, B.degree x = 0 → B.ar x x ≤ 0

def SectionPairing.positive (x : M) : Prop := x = 0 ∨ 0 < B.degree x ∧ 0 ≤ B.ar x x

theorem SectionPairing.deg_nonneg {x : M} (hx : B.positive x) : 0 ≤ B.degree x := by
  rcases hx with rfl | h
  · simp
  · exact h.1.le

theorem SectionPairing.nonnegative (hi : B.Index) {x y : M}
    (hx : B.positive x) (hy : B.positive y) : 0 ≤ B.ar x y := by
  rcases hx with rfl | ⟨hx,hx'⟩
  · simp
  rcases hy with rfl | ⟨hy,hy'⟩
  · simp
  have h := hi (B.degree y • x - B.degree x • y) (by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    B.sym y x] at h
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 * B.degree x * B.degree y by positivity)
  linarith [mul_nonneg (sq_nonneg (B.degree y)) hx',
    mul_nonneg (sq_nonneg (B.degree x)) hy']

def SectionPairing.outerGeo (a b : M × M) :=
  B.degree a.1 * B.degree b.2 + B.degree a.2 * B.degree b.1

def SectionPairing.outerAr (a b c : M × M) :=
  B.ar a.1 b.1 * B.degree c.2 + B.ar a.1 c.1 * B.degree b.2 +
    B.ar b.1 c.1 * B.degree a.2 + B.ar a.2 b.2 * B.degree c.1 +
    B.ar a.2 c.2 * B.degree b.1 + B.ar b.2 c.2 * B.degree a.1

theorem SectionPairing.outer_sym (a b c : M × M) : B.outerAr a b c = B.outerAr b a c := by
  unfold outerAr
  rw [B.sym a.1 b.1,B.sym a.2 b.2]
  ring

theorem SectionPairing.outer_swap (a b c : M × M) : B.outerAr a b c = B.outerAr a c b := by
  unfold outerAr
  rw [B.sym b.1 c.1,B.sym b.2 c.2]
  ring


def SectionPairing.square (hi : B.Index) : TripleForm (M × M) where
  ar := arith_trilinear B.outerAr
    (fun _ _ _ _ => by
      simp only [outerAr,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
      ring)
    (fun _ _ _ _ => by
      simp only [outerAr,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_eq_mul]
      ring)
    B.outer_sym B.outer_swap
  geo := LinearMap.mk₂ ℝ B.outerGeo
    (fun _ _ _ => by simp only [outerGeo,Prod.fst_add,Prod.snd_add,map_add]; ring)
    (fun _ _ _ => by
      simp only [outerGeo,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
      ring)
    (fun _ _ _ => by simp only [outerGeo,Prod.fst_add,Prod.snd_add,map_add]; ring)
    (fun _ _ _ => by
      simp only [outerGeo,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
      ring)
  sym := B.outer_sym
  swap := B.outer_swap
  nef := fun x => B.positive x.1 ∧ B.positive x.2
  positive := by
    intro a b c ha hb hc
    change 0 ≤ B.outerAr a b c
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (B.nonnegative hi ha.1 hb.1) (B.deg_nonneg hc.2))
      (mul_nonneg (B.nonnegative hi ha.1 hc.1) (B.deg_nonneg hb.2)))
      (mul_nonneg (B.nonnegative hi hb.1 hc.1) (B.deg_nonneg ha.2)))
      (mul_nonneg (B.nonnegative hi ha.2 hb.2) (B.deg_nonneg hc.1)))
      (mul_nonneg (B.nonnegative hi ha.2 hc.2) (B.deg_nonneg hb.1)))
      (mul_nonneg (B.nonnegative hi hb.2 hc.2) (B.deg_nonneg ha.1))

theorem SectionPairing.square_product (hi : B.Index) (x y z : M) :
    (B.square hi).ar (x,x) (y,y) (z,z) =
      2 * (B.ar x y * B.degree z + B.ar x z * B.degree y + B.ar y z * B.degree x) := by
  change B.outerAr _ _ _ = _
  unfold outerAr
  ring

theorem SectionPairing.square_degree (hi : B.Index) (x y : M) :
    (B.square hi).geo (x,x) (y,y) = 2 * B.degree x * B.degree y := by
  change B.outerGeo _ _ = _
  unfold outerGeo
  ring


theorem SectionPairing.outer_complete (a L : M × M) (t : ℝ)
    (h₁ : B.degree a.1 = t * B.degree L.1) (h₂ : B.degree a.2 = -t * B.degree L.2) :
    B.outerAr a a L =
      B.degree L.2 * B.ar (a.1-t • L.1) (a.1-t • L.1) +
      B.degree L.1 * B.ar (a.2+t • L.2) (a.2+t • L.2) -
      t^2 * (B.degree L.2 * B.ar L.1 L.1 + B.degree L.1 * B.ar L.2 L.2) := by
  simp only [outerAr,h₁,h₂,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,B.sym L.1 a.1,B.sym L.2 a.2]
  ring

theorem SectionPairing.square_index (hi : B.Index) {L : M × M}
    (hL : (B.square hi).nef L) (hn : L ≠ 0) :
    (B.square hi).IndexAt L := by
  intro a ha
  change B.degree a.1 * B.degree L.2 + B.degree a.2 * B.degree L.1 = 0 at ha
  change B.outerAr a a L ≤ 0
  have h₁ := B.deg_nonneg hL.1
  have h₂ := B.deg_nonneg hL.2
  have ht : ∃ t : ℝ, B.degree a.1 = t * B.degree L.1 ∧
      B.degree a.2 = -t * B.degree L.2 := by
    rcases hL.1 with h|⟨h,_⟩
    · rcases hL.2 with h'|⟨h',_⟩
      · exact False.elim (hn (Prod.ext h h'))
      · rw [h,map_zero,mul_zero,add_zero] at ha
        refine ⟨-(B.degree a.2 / B.degree L.2),?_,?_⟩
        · rw [h,map_zero,mul_zero]
          exact (mul_eq_zero.mp ha).resolve_right h'.ne'
        · rw [neg_neg,div_mul_cancel₀ _ h'.ne']
    · refine ⟨B.degree a.1 / B.degree L.1,(div_mul_cancel₀ _ h.ne').symm,?_⟩
      field_simp
      linarith
  obtain ⟨t,ht₁,ht₂⟩ := ht
  rw [B.outer_complete a L t ht₁ ht₂]
  have ha₁ := hi (a.1 - t • L.1) (by rw [map_sub,map_smul,smul_eq_mul,ht₁,sub_self])
  have ha₂ := hi (a.2 + t • L.2) (by rw [map_add,map_smul,smul_eq_mul,ht₂,neg_mul,neg_add_cancel])
  exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₂ ha₁)
    (mul_nonpos_of_nonneg_of_nonpos h₁ ha₂)).trans
    (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg h₂ (B.nonnegative hi hL.1 hL.1))
      (mul_nonneg h₁ (B.nonnegative hi hL.2 hL.2)))))

end
end Bogomolov
