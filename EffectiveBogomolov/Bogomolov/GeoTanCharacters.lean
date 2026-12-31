import Bogomolov.GeoTanRoots

/-! Analytic approximation of a character of a finite integral algebra.
One observable can be kept arbitrarily close while avoiding any prescribed
proper hypersurface. -/
namespace Bogomolov
open Set Module MvPolynomial Filter Topology
noncomputable section

variable {J R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra (MvPolynomial J ℂ) R] [IsScalarTower ℂ (MvPolynomial J ℂ) R]

def geoParameter (J : Type*) [Algebra (MvPolynomial J ℂ) R] (x : R →ₐ[ℂ] ℂ) : J → ℂ :=
  fun j => x (algebraMap (MvPolynomial J ℂ) R (X j))

theorem geoParameter_eval (x : R →ₐ[ℂ] ℂ) (f : MvPolynomial J ℂ) :
    x (algebraMap (MvPolynomial J ℂ) R f) = eval (geoParameter J x) f := by
  let B := MvPolynomial J ℂ
  have he : x.toRingHom.comp (algebraMap B R) = eval (geoParameter J x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval_C]
      change x (algebraMap B R (algebraMap ℂ B c)) = _
      rw [← IsScalarTower.algebraMap_apply,x.commutes]
      rfl
    · intro i
      rw [eval_X]
      rfl
  exact DFunLike.congr_fun he f

theorem geoParameter_root (J : Type*) [Algebra (MvPolynomial J ℂ) R]
    [IsScalarTower ℂ (MvPolynomial J ℂ) R] (x : R →ₐ[ℂ] ℂ) (b : R) :
    ((minpoly (MvPolynomial J ℂ) b).map (eval (geoParameter J x))).IsRoot (x b) := by
  let B := MvPolynomial J ℂ
  have he : (algebraMap ℂ ℂ).comp (eval (geoParameter J x)) = x.toRingHom.comp (algebraMap B R) :=
    RingHom.ext fun f => (geoParameter_eval x f).symm
  have h := Polynomial.map_aeval_eq_aeval_map he (minpoly B b) b
  rw [minpoly.aeval,map_zero,Polynomial.aeval_def] at h
  exact Polynomial.eval₂_id.symm.trans h.symm

theorem geo_approximate_one (J : Type*) [Fintype J] [IsDomain R] [Algebra.FiniteType ℂ R]
    [Algebra (MvPolynomial J ℂ) R] [IsScalarTower ℂ (MvPolynomial J ℂ) R]
    [Algebra.IsIntegral (MvPolynomial J ℂ) R] [Module.IsTorsionFree (MvPolynomial J ℂ) R]
    (x : R →ₐ[ℂ] ℂ) {f : R} (hf : f ≠ 0) (u : R) :
    ∃ p : ℕ → R →ₐ[ℂ] ℂ, (∀ n, p n f ≠ 0) ∧
      Tendsto (fun n => geoParameter J (p n)) atTop (𝓝 (geoParameter J x)) ∧
      Tendsto (fun n => p n u) atTop (𝓝 (x u)) := by
  let B := MvPolynomial J ℂ
  have hf' : IsAlgebraic B f := (Algebra.IsIntegral.isIntegral f).isAlgebraic
  obtain ⟨b,_,r,hr,hfr⟩ := hf'.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hf)
  have hm : (minpoly B u).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral u)
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp
    (geo_root_approx hm (geoParameter_root J x u) hr)
  let t := fun n => aeval (R := ℂ) (q n).1
  have ht' (n) : (t n).toRingHom = eval (q n).1 :=
    RingHom.ext fun _ => congrFun (aeval_eq_eval _) _
  choose p hp hu using fun n => geo_integral_root u (t n) (q n).2 (by
    rw [ht']
    exact (hq n).2)
  refine ⟨p,fun n hn => ?_,?_,?_⟩
  · apply (hq n).1
    have he : eval (q n).1 r = t n r := DFunLike.congr_fun (ht' n).symm r
    rw [he,← hp n,← hfr,map_mul,hn,zero_mul]
  · have he : (fun n => geoParameter J (p n)) = fun n => (q n).1 := by
      funext n j
      rw [geoParameter,hp n]
      exact aeval_X _ _
    rw [he]
    exact ht.fst_nhds
  · simp only [hu]
    exact ht.snd_nhds

end
end Bogomolov