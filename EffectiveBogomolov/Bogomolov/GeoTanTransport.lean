import Bogomolov.GeoTanJoin

/-! Transport of projective points between fields of germs.
The homogeneous Segre law forces transport to preserve addition. -/
namespace Bogomolov
open Filter Set MvPolynomial
noncomputable section
variable {I A F K L Y Z : Type*} [Field F] [Field K] [Field L]

theorem geo_postcompose_ne (τ : K →+* L) {v : I → K} (hv : v ≠ 0) : τ ∘ v ≠ 0 :=
  fun h => hv (funext fun i => τ.injective ((congrFun h i).trans (map_zero _).symm))

theorem geo_left_factor {u v x y : I → K} {a b : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0)
    (he : ∀ i j, a * (u i * v j) = b * (x i * y j)) :
    ∃ c : K, c ≠ 0 ∧ u = c • x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let c := (b*y j)/(a*v j)
  have h : u = c • x := by
    funext i
    change u i = (b*y j)/(a*v j)*x i
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero ha hj)]
    calc
      _ = a * (u i * v j) := by ring
      _ = b * (x i * y j) := he i j
      _ = _ := by ring
  exact ⟨c,fun hz => hu (by rw [h,hz,zero_smul]),h⟩

variable {l : Ultrafilter Y} {m : Ultrafilter Z} {τ : GeoGerm l F →+* GeoGerm m F}
    {P : A → I → F}

def GeoTransport (P : A → I → F) (τ : GeoGerm l F →+* GeoGerm m F)
    (x : GeoGerm l A) (z : GeoGerm m A) : Prop :=
  ∃ c : GeoGerm m F, c ≠ 0 ∧ τ ∘ geoPoint P x = c • geoPoint P z

theorem geo_transport_eval (hτ : ∀ c : F, τ (Germ.const c) = Germ.const c)
    (p : I → GeoGerm l F) (f : MvPolynomial I F) :
    τ (eval p (MvPolynomial.map (geoConst (l : Filter Y)) f)) =
      eval (τ ∘ p) (MvPolynomial.map (geoConst (m : Filter Z)) f) := by
  have he : τ.comp (geoConst (l : Filter Y)) = geoConst (m : Filter Z) := RingHom.ext hτ
  rw [eval₂_comp,eval₂_eq_eval_map,MvPolynomial.map_map,he]

theorem GeoTransport.const (P : A → I → F) (hτ : ∀ c : F, τ (Germ.const c) = Germ.const c)
    (x : A) : GeoTransport P τ (Germ.const x) (Germ.const x) :=
  ⟨1,one_ne_zero,by rw [one_smul]; exact funext fun _ => hτ _⟩

variable [AddCommGroup A] [Finite I] (H : KummerPresentation P)

include H in
theorem geo_transport_exists (hτ : ∀ c : F, τ (Germ.const c) = Germ.const c)
    (x : GeoGerm l A) : ∃ z, GeoTransport P τ x z := by
  refine geo_germ_points H.closed (τ ∘ geoPoint P x)
    (geo_postcompose_ne τ (geoPoint_ne H x)) ?_
  intro f hf
  rw [← geo_transport_eval hτ]
  suffices eval (geoPoint P x) (MvPolynomial.map (geoConst (l : Filter Y)) f) = 0 by
    rw [this,map_zero]
  induction x using Germ.inductionOn with
  | _ x =>
    refine (geo_germ_eval (l := l) (fun y => P (x y)) f).trans ?_
    exact (geo_germ_zero _).mpr (Eventually.of_forall fun y => hf.2 _)

include H in
theorem GeoTransport.add (hτ : ∀ c : F, τ (Germ.const c) = Germ.const c)
    {x y : GeoGerm l A} {u v : GeoGerm m A}
    (hx : GeoTransport P τ x u) (hy : GeoTransport P τ y v) :
    GeoTransport P τ (x+y) (u+v) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,he'⟩ := hy
  obtain ⟨c,hc,hc'⟩ := geoPoint_image H x y
  obtain ⟨d,_,hd⟩ := geoPoint_image H u v
  have hx' (i : I) : τ (geoPoint P x i) = a * geoPoint P u i := congrFun he i
  have hy' (i : I) : τ (geoPoint P y i) = b * geoPoint P v i := congrFun he' i
  have hs : τ ∘ segre (geoPoint P) x y = (a*b) • segre (geoPoint P) u v := by
    funext k
    simp only [segre,Function.comp_apply,map_mul,hx',hy',Pi.smul_apply,smul_eq_mul]
    ring
  refine geo_left_factor (geo_postcompose_ne τ (geoPoint_ne H (x+y)))
    (geo_postcompose_ne τ (geoPoint_ne H (x-y))) ((map_ne_zero_iff τ τ.injective).mpr hc)
    (y := geoPoint P (u-v)) (b := (a*b)^2*d) ?_
  intro i j
  have heq := congrArg τ (congrFun hc' (i,j))
  simp only [Pi.smul_apply,smul_eq_mul,map_mul] at heq
  rw [geo_transport_eval hτ,hs,((H.quadratic _).map _).eval_smul] at heq
  refine (show _ = τ c * τ (segre (geoPoint P) (x+y) (x-y) (i,j)) by
    rw [segre,map_mul]; rfl).trans ?_
  exact heq.symm.trans ((congrArg ((a*b)^2 * ·) (congrFun hd (i,j))).trans (mul_assoc _ _ _).symm)

include H in
theorem GeoTransport.nsmul (hτ : ∀ c : F, τ (Germ.const c) = Germ.const c)
    {x : GeoGerm l A} {u : GeoGerm m A} (hx : GeoTransport P τ x u) (n : ℕ) :
    GeoTransport P τ (n • x) (n • u) := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul]
    exact GeoTransport.const P hτ 0
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    exact ih.add H hτ hx

end
end Bogomolov
