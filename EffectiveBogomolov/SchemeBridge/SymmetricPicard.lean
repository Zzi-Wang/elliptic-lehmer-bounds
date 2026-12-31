import SchemeBridge.WeilSum

/-! Symmetric representatives of rational Picard classes under inversion. -/
open CategoryTheory AlgebraicGeometry Stacks.Picard
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [GrpObj A] [IsAbelianVariety K A]

abbrev PicQ := ℚ ⊗[ℤ] (ofScheme A.left)

def classOfLine (L : Line A.left) : ofScheme A.left :=
  A.left.picardClass L.val (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ L.prop)

def repLine (c : ofScheme A.left) : Line A.left :=
  let M := picardRepresentative A.left.toRingedSpace c
  ⟨M.obj,Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ M.property⟩

omit [IsAbelianVariety K A] [GrpObj A] in
theorem repLine_class (c : ofScheme A.left) : classOfLine A (repLine A c) = c :=
  classOf_picardRepresentative A.left.toRingedSpace c

def pullInv : ofScheme A.left →+ ofScheme A.left :=
  schemePullbackClassHom (GrpObj.inv (X := A)).left

omit [IsAbelianVariety K A] in
theorem pullInv_twice (c : ofScheme A.left) : pullInv A (pullInv A c) = c := by
  have he : (GrpObj.inv (X := A)).left ≫ (GrpObj.inv (X := A)).left = 𝟙 A.left := by
    rw [← Over.comp_left,GrpObj.inv_comp_inv]
    rfl
  change schemePullbackClass _ (schemePullbackClass _ c) = _
  rw [schemePullbackClass_comp,he,schemePullbackClass_id]

def invRat : PicQ A →ₗ[ℚ] PicQ A := (pullInv A).toIntLinearMap.baseChange ℚ

omit [IsAbelianVariety K A] in
theorem invRat_tmul (c : ofScheme A.left) (a : ℚ) :
    invRat A (a ⊗ₜ[ℤ] c) = a ⊗ₜ[ℤ] (pullInv A c) := rfl

omit [IsAbelianVariety K A] in
theorem invRat_twice (c : PicQ A) : invRat A (invRat A c) = c := by
  induction c using TensorProduct.inductionOn with
  | tmul a x => rw [invRat_tmul,invRat_tmul,pullInv_twice]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def evenPart : PicQ A →ₗ[ℚ] PicQ A :=
  (1/2 : ℚ) • (LinearMap.id + invRat A)

omit [IsAbelianVariety K A] in
theorem evenPart_apply (c : PicQ A) : evenPart A c = (1/2:ℚ) • (c + invRat A c) := rfl

theorem evenPart_even (c : PicQ A) : Faltings.IsEvenClass K A (evenPart A c) := by
  change invRat A (evenPart A c) = _
  rw [evenPart_apply,map_smul,map_add,invRat_twice,add_comm]

theorem evenPart_fixed {c : PicQ A} (h : Faltings.IsEvenClass K A c) :
    evenPart A c = c := by
  change invRat A c = c at h
  rw [evenPart_apply,h,← two_smul ℚ c,smul_smul]
  norm_num

omit [IsAbelianVariety K A] in
theorem evenPart_tmul (c : ofScheme A.left) (a : ℚ) :
    evenPart A (a ⊗ₜ[ℤ] c) = (a/2) ⊗ₜ[ℤ] (c + pullInv A c) := by
  rw [evenPart_apply,invRat_tmul,← TensorProduct.tmul_add,TensorProduct.smul_tmul',
    smul_eq_mul,show (1/2:ℚ)*a = a/2 from by ring]


theorem evenPart_line (L : Polarization A) : evenPart A L.rational = L.rational :=
  evenPart_fixed A L.even

theorem even_sum {I : Type*} [Fintype I] (a : I → ℚ) (D : I → PicQ A)
    (he : ∀ i, Faltings.IsEvenClass K A (D i)) :
    Faltings.IsEvenClass K A (∑ i, a i • D i) := by
  change invRat A _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,show invRat A (D i) = D i from he i]

omit [IsAbelianVariety K A] in
theorem pullInv_of_polarization (L : Polarization A) : pullInv A L.pic = L.pic :=
  (L.pullback_pic _).trans L.symmetric

end SchemeBridge
end
