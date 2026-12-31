import SchemeBridge.BiChart
import Bogomolov.BiScaling

/-! Transport of coordinate families by an isomorphism of line bundles. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Faltings
open scoped MonoidalCategory LinearAlgebra.Projectivization
open Stacks.ProjectiveFromSections (resT resO)
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafInternalHom.schemeMonoidalCategory
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse
variable {K : Type u} [Field K] {n : ℕ} {Y : Scheme.{u}}

open Stacks.ProjectiveFromSections (div_smul eq_of_smul_eq_smul nvOpen)
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

instance pairBundle_invertible (ψ : Y ⟶ projPair K n) (d e : ℕ) :
    Stacks.Ample.IsInvertibleModule Y (pairBundle ψ d e) := by
  unfold pairBundle projTwisting
  infer_instance

theorem exists_unit_between_frames {M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y M]
    {U : Y.Opens} {s r : Γ(M, ⊤)} (hs : U ≤ nvOpen M s) (hr : U ≤ nvOpen M r) :
    ∃ a : Γ(Y,U), IsUnit a ∧ resT U s = a • resT U r := by
  let a := Stacks.ProjectiveFromSections.div r hr (resT U s)
  let b := Stacks.ProjectiveFromSections.div s hs (resT U r)
  have ha : a • resT U r = resT U s := div_smul _ _ _
  have hb : b • resT U s = resT U r := div_smul _ _ _
  have hab : a*b = 1 := by
    apply eq_of_smul_eq_smul s hs
    rw [mul_smul,hb,ha,one_smul]
  exact ⟨a,IsUnit.of_mul_eq_one b hab,ha.symm⟩

theorem transport_chart_scalars {M N : Y.Modules} [Stacks.Ample.IsInvertibleModule Y N]
    (T : M ≅ N) {U V : Y.Opens} {s : Γ(M, ⊤)} {r : Γ(N, ⊤)}
    (hs : (U : Set Y) ⊆ Stacks.Ample.nonvanishingLocus M s)
    (hr : V ≤ nvOpen N r)
    (t : Spec (.of K) ⟶ Y) (hU : ⊤ ≤ t ⁻¹ᵁ U) (hV : ⊤ ≤ t ⁻¹ᵁ V) :
    ∃ c : K, c ≠ 0 ∧ ∀ (p : Γ(M,⊤)) (q : Γ(N,⊤)) (a : Γ(Y,U)) (b : Γ(Y,V)),
      resT U p = a • resT U s → resT V q = b • resT V r → T.hom.app ⊤ p = q →
        pointEval t V hV b = c * pointEval t U hU a := by
  let W := U ⊓ V
  have hw : ⊤ ≤ t ⁻¹ᵁ W := fun _ ha => ⟨hU ha,hV ha⟩
  have hsu : W ≤ nvOpen N (T.hom.app ⊤ s) := by
    change (W : Set Y) ⊆ Stacks.Ample.nonvanishingLocus N (T.hom.app ⊤ s)
    rw [Stacks.Ample.nonvanishingLocus_congr]
    exact fun _ hx => hs hx.1
  have hrw : W ≤ nvOpen N r := inf_le_right.trans hr
  obtain ⟨m,hm,hframe⟩ := exists_unit_between_frames hsu hrw
  refine ⟨pointEval t W hw m,(hm.map (pointEval t W hw)).ne_zero,?_⟩
  intro p q a b hp hq he
  have nat (x : Γ(M,⊤)) : resT W (T.hom.app ⊤ x) = T.hom.app W (resT W x) :=
    (PresheafOfModules.naturality_apply T.hom.val (homOfLE (le_top : W ≤ ⊤)).op x).symm
  have h : resO (inf_le_right : W ≤ V) b = m * resO (inf_le_left : W ≤ U) a := by
    apply eq_of_smul_eq_smul r hrw
    rw [← resT_eq_smul_of_le (inf_le_right : W ≤ V) hq,← he,nat,
      resT_eq_smul_of_le (inf_le_left : W ≤ U) hp,Scheme.Modules.Hom.app_smul,← nat,hframe,
      mul_comm, mul_smul]
  have heval := congrArg (pointEval t W hw) h
  rw [map_mul,pointEval_res _ hw,pointEval_res _ hw] at heval
  exact heval

end SchemeBridge
end

