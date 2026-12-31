import Bogomolov.GeoTanTransfer

/-! Descent from the field of germs. The Segre formulas imply that
the subgroup of points defined over the extension is closed under the
group law. There is no choice of an algebraic group law as an input. -/
namespace Bogomolov
open Filter MvPolynomial Set
noncomputable section
variable {Y A I F L G : Type*} [Field F] [Field L] [Field G]

def GeoOver (τ : L →+* G) (v : I → G) : Prop :=
  ∃ (q : I → L) (c : G), c ≠ 0 ∧ τ ∘ q = c • v

theorem geo_proportional (τ : L →+* G) {x y : I → L} {c : G}
    (hy : y ≠ 0) (hc : c ≠ 0) (he : τ ∘ x = c • (τ ∘ y)) :
    ∃ a : L, a ≠ 0 ∧ x = a • y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have he' (j : I) : τ (x j) = c * τ (y j) := congrFun he j
  have h : τ (x i / y i) = c := by
    rw [map_div₀,he',mul_div_cancel_right₀ _ ((map_ne_zero_iff τ τ.injective).mpr hi)]
  refine ⟨x i / y i,fun hz => hc (by rw [← h,hz,map_zero]),?_⟩
  funext j
  apply τ.injective
  rw [Pi.smul_apply,smul_eq_mul,map_mul,h,he']

variable {σ : F →+* L} {l : Ultrafilter Y} (E : GeoExtension σ l)

theorem GeoExtension.map_eval (p : I → L) (f : MvPolynomial I F) :
    E.lift (eval p (MvPolynomial.map σ f)) =
      eval (E.lift ∘ p) (MvPolynomial.map (geoConst (l : Filter Y)) f) := by
  have he : E.lift.comp σ = geoConst (l : Filter Y) := RingHom.ext E.eq_const
  rw [eval₂_comp,eval₂_eq_eval_map,MvPolynomial.map_map,he]

variable [AddCommGroup A] {P : A → I → F} (H : KummerPresentation P)

theorem GeoExtension.product {x y : GeoGerm l A} {p q : I → L} {a b : GeoGerm l F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : E.lift ∘ p = a • geoPoint P x)
    (hq : E.lift ∘ q = b • geoPoint P y) :
    ∃ c : GeoGerm l F, c ≠ 0 ∧
      (fun i => E.lift (eval (fun k : I × I => p k.1 * q k.2) (MvPolynomial.map σ (H.forms i)))) =
      c • segre (geoPoint P) (x+y) (x-y) := by
  obtain ⟨c,hc,he⟩ := geoPoint_image H x y
  have hp' (i : I) : E.lift (p i) = a * geoPoint P x i := congrFun hp i
  have hq' (i : I) : E.lift (q i) = b * geoPoint P y i := congrFun hq i
  have hx : E.lift ∘ (fun k : I × I => p k.1 * q k.2) =
      (a*b) • segre (geoPoint P) x y := by
    funext k
    simp only [Function.comp_apply,map_mul,hp',hq',Pi.smul_apply,smul_eq_mul,segre]
    ring
  refine ⟨(a*b)^2 * c, mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) hc,?_⟩
  funext i
  rw [E.map_eval,hx,((H.quadratic i).map _).eval_smul]
  exact (congrArg ((a*b)^2 * ·) (congrFun he i)).trans (mul_assoc _ _ _).symm

variable [Finite I]

include H in
theorem GeoExtension.sum_diff {x y : GeoGerm l A}
    (hx : GeoOver E.lift (geoPoint P x)) (hy : GeoOver E.lift (geoPoint P y)) :
    GeoOver E.lift (geoPoint P (x+y)) ∧ GeoOver E.lift (geoPoint P (x-y)) := by
  obtain ⟨p,a,ha,hp⟩ := hx
  obtain ⟨q,b,hb,hq⟩ := hy
  obtain ⟨c,hc,he⟩ := E.product H ha hb hp hq
  let r := fun i => eval (fun k : I × I => p k.1 * q k.2) (MvPolynomial.map σ (H.forms i))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (geoPoint_ne H (x+y))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (geoPoint_ne H (x-y))
  constructor
  · refine ⟨fun k => r (k,j),c * geoPoint P (x-y) j,mul_ne_zero hc hj,?_⟩
    funext k
    refine (congrFun he (k,j)).trans ?_
    simp only [Pi.smul_apply,smul_eq_mul,segre]
    ring
  · refine ⟨fun k => r (i,k),c * geoPoint P (x+y) i,mul_ne_zero hc hi,?_⟩
    funext k
    exact (congrFun he (i,k)).trans (mul_assoc _ _ _).symm

omit [Finite I] [AddCommGroup A] in
theorem GeoExtension.over_const (P : A → I → F) (x : A) :
    GeoOver E.lift (geoPoint P (Germ.const x)) := by
  refine ⟨σ ∘ P x,1,one_ne_zero,?_⟩
  rw [one_smul]
  exact funext fun _ => E.eq_const _

def GeoExtension.points : AddSubgroup (GeoGerm l A) where
  carrier := {x | GeoOver E.lift (geoPoint P x)}
  zero_mem' := E.over_const P 0
  add_mem' {x y} hx hy := (E.sum_diff H hx hy).1
  neg_mem' {x} hx := by
    have hd := (E.sum_diff H (E.over_const P 0) hx).2
    change GeoOver E.lift (geoPoint P (0-x)) at hd
    rw [zero_sub] at hd
    exact hd

def GeoExtension.embed : A →+ E.points H where
  toFun x := ⟨Germ.const x,E.over_const P x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def GeoExtension.coords (x : E.points H) : I → L :=
  Classical.choose (show GeoOver E.lift (geoPoint P x.val) from x.prop)

theorem GeoExtension.coords_over (x : E.points H) :
    ∃ a : GeoGerm l F, a ≠ 0 ∧ E.lift ∘ E.coords H x = a • geoPoint P x.val :=
  Classical.choose_spec (show GeoOver E.lift (geoPoint P x.val) from x.prop)

theorem GeoExtension.coords_ne (x : E.points H) : E.coords H x ≠ 0 := by
  obtain ⟨a,ha,he⟩ := E.coords_over H x
  intro h
  rw [h,show E.lift ∘ (0 : I → L) = 0 from funext fun _ => map_zero _,eq_comm,
    smul_eq_zero] at he
  exact he.elim ha (geoPoint_ne H x.val)

theorem GeoExtension.coords_embed (x : A) :
    ∃ a : L, a ≠ 0 ∧ E.coords H (E.embed H x) = a • (σ ∘ P x) := by
  obtain ⟨a,ha,he⟩ := E.coords_over H (E.embed H x)
  have hn : σ ∘ P x ≠ 0 := by
    intro h
    apply H.nonzero x
    exact funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm)
  refine geo_proportional E.lift hn ha ?_
  have hg : E.lift ∘ (σ ∘ P x) = geoPoint P (E.embed H x).val :=
    funext fun _ => E.eq_const _
  rw [hg,he]

end
end Bogomolov
