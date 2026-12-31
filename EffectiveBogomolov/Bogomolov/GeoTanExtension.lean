import Bogomolov.GeoTanSpan
import Mathlib.RingTheory.Jacobson.Ring

/-! Every extension of an algebraically closed field embeds into a field
of germs of the original field. This lets us specialize group laws,
which initially hold only on the given rational points, to any extension.
The specializations are obtained by reducing finite type subalgebras
modulo maximal ideals. -/
namespace Bogomolov
open Filter Set
noncomputable section
variable {F L Y : Type*} [Field F] [Field L]

def geoConst (l : Filter Y) : F →+* l.Germ F where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

structure GeoExtension (σ : F →+* L) (l : Ultrafilter Y) where
  lift : L →+* (l : Filter Y).Germ F
  eq_const : ∀ x : F, lift (σ x) = Germ.const x

theorem geo_specialization [IsAlgClosed F] (R : Type*) [CommRing R]
    [Nontrivial R] [Algebra F R] [Algebra.FiniteType F R] :
    Nonempty (R →ₐ[F] F) := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  have _ := finite_of_finite_type_of_isJacobsonRing F (R ⧸ M)
  exact ⟨(IsAlgClosed.lift : (R ⧸ M) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F M)⟩

def geoExtension [IsAlgClosed F] (σ : F →+* L) :
    GeoExtension σ (Ultrafilter.of (atTop : Filter (Finset L))) := by
  classical
  let _ := σ.toAlgebra
  let l := Ultrafilter.of (atTop : Filter (Finset L))
  let R (s : Finset L) := Algebra.adjoin F (s : Set L)
  have hR (s : Finset L) : Algebra.FiniteType F (R s) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  let φ (s : Finset L) : R s →ₐ[F] F :=
    Classical.choice (geo_specialization (R s))
  let ψ (x : L) (s : Finset L) := if h : x ∈ R s then φ s ⟨x,h⟩ else 0
  have hψ {s : Finset L} {x : L} (hx : x ∈ R s) : ψ x s = φ s ⟨x,hx⟩ := dite_eq_left hx
  have hev (x : L) : ∀ᶠ s in (l : Filter (Finset L)), x ∈ R s := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({x} : Finset L)] with s hs
    exact Algebra.subset_adjoin (hs (Finset.mem_singleton_self _))
  have hbase (x : F) :
      Germ.ofFun (l := (l : Filter (Finset L))) (ψ (σ x)) = Germ.const x := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    rw [hψ (x := σ x) ((R s).algebraMap_mem x)]
    exact (φ s).commutes x
  refine ⟨{ toFun := fun x => Germ.ofFun (ψ x)
            map_zero' := by have h := hbase 0; rw [map_zero] at h; exact h
            map_one' := by have h := hbase 1; rw [map_one] at h; exact h
            map_add' := ?_
            map_mul' := ?_ },hbase⟩
  · intro x y
    rw [← Germ.coe_mul,Germ.coe_eq]
    filter_upwards [hev x,hev y] with s hx hy
    rw [Pi.mul_apply,hψ hx,hψ hy,hψ ((R s).mul_mem hx hy)]
    exact map_mul (φ s) ⟨x,hx⟩ ⟨y,hy⟩
  · intro x y
    rw [← Germ.coe_add,Germ.coe_eq]
    filter_upwards [hev x,hev y] with s hx hy
    rw [Pi.add_apply,hψ hx,hψ hy,hψ ((R s).add_mem hx hy)]
    exact map_add (φ s) ⟨x,hx⟩ ⟨y,hy⟩

end
end Bogomolov
