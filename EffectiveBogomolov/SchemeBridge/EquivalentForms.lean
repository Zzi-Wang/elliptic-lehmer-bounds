import SchemeBridge.Main
import SchemeBridge.PicardRepresentative
import SchemeBridge.ProjectiveConclusion

/-! Equivalent forms and checks on the two extrema in the statement. -/

open CategoryTheory AlgebraicGeometry Bogomolov Set NumberField
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

open scoped TensorProduct

/-- The quantifier on polarizations covers every ample, even element
of the rational Picard group. -/
theorem paperV_rational (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety K A] :
    let _ := abelian_projective A
    ∀ c : ℚ ⊗[ℤ] Stacks.Picard.ofScheme A.left,
      Faltings.IsAmpleClass A.hom (TensorProduct.comm ℤ ℚ _ c) → Faltings.IsEvenClass K A c →
      ∃ L : Polarization A, L.rational = c ∧
        ∀ X : Subvar A.left, proper A X → 0 < dim X.val.subscheme → schemeTransverse A X →
          PaperVBound A L X ∧ PaperVDegreeBound A L X :=
  (paperV_iff_rational_ample (A := A)).mp (paperV A)

variable (L : Polarization A) (X : Subvar A.left)

theorem Realization.thresholdSet (R : Realization L) :
    {a : ℝ | closure (underlyingMap A X '' {x : pointsOn A X | L.height x ≤ a}) =
      (X.val.support : Set A.left)} =
    thresholds R.P R.m (pointsOn A X) := by
  rw [R.height,thresholds,subZariski,R.topology]
  ext a
  exact (dense_on_subvar A X _).symm

theorem Polarization.minimum_isGLB (hx : proper A X) :
    IsGLB {a : ℝ | closure (underlyingMap A X '' {x : pointsOn A X | L.height x ≤ a}) =
      (X.val.support : Set A.left)} (L.minimum X) := by
  let R := L.realization
  have hs := R.proper X hx
  unfold Polarization.minimum schemeMinimum
  rw [Realization.thresholdSet L X R]
  exact isGLB_csInf (thresholds_nonempty R.model R.m hs)
    ⟨0,fun _ ha => threshold_nonneg R.model hs ha⟩

theorem Polarization.obstruction_isLeast (hx : proper A X) :
    IsLeast (Set.range fun Z : Obstructions A X => L.obstructionRatio Z.val)
      (L.obstruction X) := by
  obtain ⟨Z,hZ⟩ := L.obstruction_attained X hx
  refine ⟨⟨Z,hZ.symm⟩,?_⟩
  rintro _ ⟨Y,rfl⟩
  exact L.obstruction_le X Y

theorem paperV_dense_threshold (hx : proper A X) (hd : 0 < dim X.val.subscheme)
    (ht : schemeTransverse A X) {a : ℝ}
    (ha : closure (underlyingMap A X '' {x : pointsOn A X | L.height x ≤ a}) =
      (X.val.support : Set A.left)) :
    baseConstant (dim A.left) / L.obstruction X ≤ a := by
  have hb : baseConstant (dim A.left) / L.obstruction X ≤ L.minimum X :=
    paperV A L X hx hd ht
  exact hb.trans ((L.minimum_isGLB X hx).1 ha)

theorem paperV_height (hx : proper A X) (hd : 0 < dim X.val.subscheme)
    (ht : schemeTransverse A X) (f : Points A → ℝ)
    (hf : Faltings.IsNeronTateHeight A L.rational (f ∘ (asSection A).symm)) :
    baseConstant (dim A.left) / L.obstruction X ≤ schemeMinimum A X f := by
  rw [L.height_unique f hf]
  exact paperV A L X hx hd ht

end SchemeBridge
end
