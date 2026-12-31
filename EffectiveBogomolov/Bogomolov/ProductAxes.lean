import Bogomolov.MetricPowerLevi
import Bogomolov.GeoTanChow
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Uniformization of the Segre square, with the two factors in
the original Euclidean coordinates. -/

open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)

local notation "V" => geoLie H.toKummerPresentation
local notation "W" => geoLie H.squareModel.toKummerPresentation

def squareForward : W →ₗ[ℂ] V × V :=
  LinearMap.prod (geoExpLift H ((AddMonoidHom.fst A A).comp (geoExp H.squareModel)))
    (geoExpLift H ((AddMonoidHom.snd A A).comp (geoExp H.squareModel)))

def squareBackward : V × V →ₗ[ℂ] W :=
  geoExpLift H.squareModel ((geoExp H).prodMap (geoExp H))

theorem squareForward_spec (z : W) :
    (geoExp H (squareForward H z).1,geoExp H (squareForward H z).2) =
      geoExp H.squareModel z := by
  have hp := GeoHolomorphic.split H.toKummerPresentation
    (f := (AddMonoidHom.fst A A).comp (geoExp H.squareModel))
    (g := (AddMonoidHom.snd A A).comp (geoExp H.squareModel))
    (geoExp_holomorphic_zero H.squareModel)
  exact Prod.ext (geoExpLift_spec H _ hp.1 z) (geoExpLift_spec H _ hp.2 z)

theorem squareBackward_spec (z : V × V) :
    geoExp H.squareModel (squareBackward H z) = (geoExp H z.1,geoExp H z.2) := by
  apply geoExpLift_spec H.squareModel ((geoExp H).prodMap (geoExp H))
  have h₁ := (ContinuousLinearMap.fst ℂ V V).analyticAt 0
  have h₂ := (ContinuousLinearMap.snd ℂ V V).analyticAt 0
  exact ((geoExp_holomorphic H _).comp h₁).pair ((geoExp_holomorphic H _).comp h₂)

def geoSquareLie : W ≃ₗ[ℂ] V × V :=
  LinearEquiv.ofLinearMap (squareForward H) (squareBackward H) (by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply geoExp_no_line H
      intro t
      rw [smul_sub,map_sub,sub_eq_zero]
      have h := (squareForward_spec H (squareBackward H (t • z))).trans
        (squareBackward_spec H (t • z))
      rw [map_smul,map_smul] at h
      exact congrArg Prod.fst h
    · apply sub_eq_zero.mp
      apply geoExp_no_line H
      intro t
      rw [smul_sub,map_sub,sub_eq_zero]
      have h := (squareForward_spec H (squareBackward H (t • z))).trans
        (squareBackward_spec H (t • z))
      rw [map_smul,map_smul] at h
      exact congrArg Prod.snd h) (by
    apply LinearMap.ext
    intro z
    apply sub_eq_zero.mp
    apply geoExp_no_line H.squareModel
    intro t
    rw [smul_sub,map_sub,sub_eq_zero]
    have h := (squareBackward_spec H (squareForward H (t • z))).trans
      (squareForward_spec H (t • z))
    rw [map_smul,map_smul] at h
    exact h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

def squareAxes : W ≃ₗ[ℝ] WithLp 2 (E × E) :=
  ((geoSquareLie H).restrictScalars ℝ).trans
    ((e.prodCongr e).trans (WithLp.linearEquiv 2 ℝ (E × E)).symm)

theorem squareUniform (z : WithLp 2 (E × E)) :
    geoUniform H.squareModel (squareAxes H e) z =
      (geoUniform H e z.ofLp.1,geoUniform H e z.ofLp.2) :=
  squareBackward_spec H (e.symm z.ofLp.1,e.symm z.ofLp.2)

end
end Bogomolov
