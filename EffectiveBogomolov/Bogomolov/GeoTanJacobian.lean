import Bogomolov.GeoTanNormal

/-! Polynomial vector fields obtained by multiplying the inverse
Jacobian by the determinant. The adjugate identities are valid even
where the determinant vanishes. -/
namespace Bogomolov
open Set Module MvPolynomial Matrix
noncomputable section
variable {I F : Type*} [Field F]

theorem geo_directional_polynomial (f : MvPolynomial I F) (v : I → MvPolynomial I F) :
    ∃ g : MvPolynomial I F, ∀ x, eval x g = geoDeriv x f (geoPoly v x) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ => by rw [map_zero,geoDeriv_C]⟩
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨w,hw⟩ := hg
    exact ⟨u+w,fun x => by rw [map_add,hu,hw,geoDeriv_add,LinearMap.add_apply]⟩
  | mul_X f i hf =>
    obtain ⟨u,hu⟩ := hf
    refine ⟨f * v i + u * X i,fun x => ?_⟩
    rw [map_add,map_mul,map_mul,hu,geoDeriv_mul,geoDeriv_X]
    rfl

def geoDirectional (f : MvPolynomial I F) (v : I → MvPolynomial I F) :=
  Classical.choose (geo_directional_polynomial f v)

theorem geoDirectional_eval (f : MvPolynomial I F) (v : I → MvPolynomial I F)
    (x : I → F) :
    eval x (geoDirectional f v) = geoDeriv x f (geoPoly v x) :=
  Classical.choose_spec (geo_directional_polynomial f v) x

variable [Fintype I] [DecidableEq I]

def geoJac (G : I → MvPolynomial I F) : Matrix I I (MvPolynomial I F) :=
  Matrix.of fun i j => geoDirectional (G i) (fun k => C ((Pi.single j 1 : I → F) k))

theorem geoJac_eval (G : I → MvPolynomial I F) (x : I → F) :
    (eval x).mapMatrix (geoJac G) = LinearMap.toMatrix' (geoDPoly G x) := by
  ext i j
  change eval x (geoDirectional (G i) _) = _
  rw [geoDirectional_eval,LinearMap.toMatrix'_apply]
  have he : geoPoly (fun k => C ((Pi.single j 1 : I → F) k)) x = Pi.single j 1 :=
    by funext k; rw [geoPoly,eval_C]
  rw [he]
  rfl

variable {U : Ideal (MvPolynomial I F)} {p : I → F} {i : I} (N : GeoNormal U p i)

def GeoNormal.jac := (geoJac N.G).det

def GeoNormal.liftField (v : I → F) : I → MvPolynomial I F :=
  (geoJac N.G).adjugate *ᵥ (fun i => C (v i))

def GeoNormal.liftDeriv (v : I → F) (f : MvPolynomial I F) :=
  geoDirectional f (N.liftField v)

theorem GeoNormal.jac_eval (x : I → F) :
    eval x N.jac = (LinearMap.toMatrix' (geoDPoly N.G x)).det := by
  rw [GeoNormal.jac,RingHom.map_det,geoJac_eval]

theorem GeoNormal.jac_initial : eval p N.jac = 1 := by
  rw [N.jac_eval,N.initial,LinearMap.toMatrix'_id,Matrix.det_one]

theorem GeoNormal.liftField_eval (v x : I → F) :
    geoPoly (N.liftField v) x = (LinearMap.toMatrix' (geoDPoly N.G x)).adjugate *ᵥ v := by
  funext k
  rw [geoPoly,GeoNormal.liftField,RingHom.map_mulVec]
  have he : (geoJac N.G).adjugate.map (eval x) =
      (LinearMap.toMatrix' (geoDPoly N.G x)).adjugate :=
    ((eval x).map_adjugate (geoJac N.G)).trans (congrArg Matrix.adjugate (geoJac_eval _ _))
  rw [he]
  simp only [Function.comp_def,eval_C]

theorem GeoNormal.liftField_direction (x u : I → F) :
    geoPoly (N.liftField (geoDPoly N.G x u)) x = eval x N.jac • u := by
  rw [N.liftField_eval,N.jac_eval]
  conv_lhs =>
    rhs
    rw [← LinearMap.toMatrix'_mulVec]
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem GeoNormal.liftDeriv_eval (v x u : I → F) (h : geoDPoly N.G x u = v)
    (f : MvPolynomial I F) :
    eval x (N.liftDeriv v f) = eval x N.jac * geoDeriv x f u := by
  rw [GeoNormal.liftDeriv,geoDirectional_eval,← h,N.liftField_direction,map_smul,smul_eq_mul]

theorem GeoNormal.jac_injective {x : I → F} (hx : eval x N.jac ≠ 0) :
    Function.Injective (geoDPoly N.G x) := by
  rw [N.jac_eval] at hx
  have h := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
  intro u v he
  exact h (by rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,he])

theorem GeoNormal.tangent_range {x : I → F} (hx : eval x N.jac ≠ 0)
    (hd : finrank F (geoAffineTangent U x) = finrank F (geoAffineTangent U p)) :
    (geoAffineTangent U x).map (geoDPoly N.G x) = geoAffineTangent U p := by
  let W := geoAffineTangent U x
  have h := LinearMap.finrank_range_of_inj
    (f := (geoDPoly N.G x).comp W.subtype) ((N.jac_injective hx).comp W.subtype_injective)
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  refine Submodule.eq_of_le_of_finrank_eq ?_ (h.trans hd)
  rintro _ ⟨v,hv,rfl⟩
  rw [N.tangent _ _ hv]
  exact N.mem v

end
end Bogomolov
