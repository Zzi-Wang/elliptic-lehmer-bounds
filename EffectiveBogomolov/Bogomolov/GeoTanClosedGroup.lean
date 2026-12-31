import Bogomolov.GeoTanSegreLaw
import Bogomolov.GeoTanDivisible

/-! The Zariski closure of a subgroup is a subgroup even though the
Zariski topology on a product is finer than the product topology.
An irreducible closed subgroup inherits all the projective group laws. -/
namespace Bogomolov
open Set
noncomputable section
variable {I F A : Type*} [Field F] [AddCommGroup A] {P : A → I → F}
    (D : PolarizedModel P) (Y : AddSubgroup A)

def geoZarGroup : AddSubgroup A where
  carrier := @closure A (zariski P) (Y : Set A)
  zero_mem' := by
    let _ := zariski P
    exact subset_closure Y.zero_mem
  add_mem' := by
    let _ := zariski P
    have ha {x : A} (hx : x ∈ Y) {y : A} (hy : y ∈ closure (Y : Set A)) :
        x+y ∈ closure (Y : Set A) := by
      rw [add_comm]
      have hh : MapsTo (fun y => y+x) (Y : Set A) Y :=
        fun _ h => Y.add_mem h hx
      exact hh.closure (D.translate x) hy
    intro x y hx hy
    have hh : MapsTo (fun x => x+y) (Y : Set A) (closure (Y : Set A)) :=
      fun _ h => ha h hy
    exact closure_closure (s := (Y : Set A)) ▸ hh.closure (D.translate y) hx
  neg_mem' := by
    let _ := zariski P
    let _ := zariski (segreSquare P)
    have hc : Continuous (fun x : A => -x) := by
      simpa only [Function.comp_def,zero_sub] using
        (segre_snd D.nonzero).comp (D.sum_diff.comp (segre_slice_first P 0))
    exact (show MapsTo (fun x : A => -x) (Y : Set A) Y from fun _ h => Y.neg_mem h).closure hc

omit [AddCommGroup A] in
theorem geo_restrict_irreducible {S : Set A} (hi : @IsIrreducible _ (zariski P) S) :
    @IsIrreducible _ (zariski (fun x : S => P x)) univ := by
  let _ := zariski P
  let _ := zariski (fun x : S => P x)
  refine ⟨⟨⟨hi.1.choose,hi.1.choose_spec⟩,trivial⟩,?_⟩
  rintro U V hU hV ⟨a,_,ha⟩ ⟨b,_,hb⟩
  obtain ⟨_,f,hf,hfa,hf'⟩ := hU _ ha
  obtain ⟨_,g,hg,hgb,hg'⟩ := hV _ hb
  obtain ⟨x,hx,hx₁,hx₂⟩ := hi.2 _ _ (basic_open P hf) (basic_open P hg)
    ⟨_,a.prop,hfa⟩ ⟨_,b.prop,hgb⟩
  exact ⟨⟨x,hx⟩,trivial,hf' _ hx₁,hg' _ hx₂⟩

def geoSubgroupModel (hc : @IsClosed A (zariski P) Y)
    (hi : @IsIrreducible A (zariski P) Y) : PolarizedModel (fun x : Y => P x.val) where
  nonzero x := D.nonzero x.val
  closed := closed_locus D.closed hc
  forms := D.forms
  quadratic := D.quadratic
  image x y := D.image x.val y.val
  separates x y c h he := Subtype.ext (D.separates x.val y.val c h he)
  integral := geo_restrict_irreducible hi

variable [Fintype I] [CharZero F] [IsAlgClosed F]

theorem geoZarGroup_power (hi : @IsIrreducible A (zariski P) (Y : Set A))
    {n : ℕ} (hn : 0 < n) (x : A) (hx : x ∈ geoZarGroup D Y) :
    ∃ y ∈ geoZarGroup D Y, n • y = x := by
  let _ := zariski P
  let Z := geoZarGroup D Y
  let M := geoSubgroupModel D Z isClosed_closure hi.closure
  obtain ⟨y,hy⟩ := geo_power_surjective M hn (⟨x,hx⟩ : Z)
  exact ⟨y.val,y.prop,congrArg Subtype.val hy⟩

end
end Bogomolov