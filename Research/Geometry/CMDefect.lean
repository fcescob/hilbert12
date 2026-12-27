import Research.Geometry.CMScalarComposite

/-! Bookkeeping for products of the comparisons up to rational scalars. No
quasi-isogeny category is needed: the two cleared maps are honest morphisms. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical
set_option maxHeartbeats 800000

variable {E : Type} [Field E] [NumberField E]

def toUnit (a : 𝓞 E) (ha : a ≠ 0) : Eˣ :=
  Units.mk0 (a : E) ((map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective _ _)).mpr ha)

@[simp] lemma toUnit_val (a : 𝓞 E) (ha : a ≠ 0) : (toUnit a ha).val = (a : E) := rfl

lemma toUnit_mul (a b : 𝓞 E) (ha : a ≠ 0) (hb : b ≠ 0) :
    toUnit (a*b) (mul_ne_zero ha hb) = toUnit a ha * toUnit b hb :=
  Units.ext (map_mul (algebraMap (𝓞 E) E) a b)

section Scaled
variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}
  (G : GoodModel E L η)

/-- `f = k g`, as an equality after clearing denominators. -/
def Scaled (f g : G.A.left ⟶ G.A.left) (k : Eˣ) : Prop :=
  ∃ (a b : 𝓞 E) (ha : a ≠ 0) (hb : b ≠ 0), toUnit a ha = k * toUnit b hb ∧
    f ≫ G.mulMap b = g ≫ G.mulMap a

namespace Scaled
variable {G} {f g h : G.A.left ⟶ G.A.left} {k d : Eˣ}

lemma of_eq (he : f = g) : Scaled G f g 1 :=
  ⟨1,1,one_ne_zero,one_ne_zero,(one_mul _).symm,by rw [he]⟩

lemma of_integral {a : 𝓞 E} (ha : a ≠ 0) (he : f = g ≫ G.mulMap a) :
    Scaled G f g (toUnit a ha) :=
  ⟨a,1,ha,one_ne_zero,by rw [show toUnit (1 : 𝓞 E) one_ne_zero = 1 from Units.ext (map_one
    (algebraMap (𝓞 E) E)),mul_one],by rw [G.mulMap_one,Category.comp_id,he]⟩

lemma precomp (e : Scaled G f g k) (t : G.A.left ⟶ G.A.left) : Scaled G (t ≫ f) (t ≫ g) k := by
  obtain ⟨a,b,ha,hb,r,s⟩ := e
  exact ⟨a,b,ha,hb,r,by rw [Category.assoc,s,Category.assoc]⟩

lemma postcomp (e : Scaled G f g k) {s : Base L ⟶ Base L} {t : G.A.left ⟶ G.A.left}
    (ht : RelativeLinear (𝓞 E) G.A G.A s t) : Scaled G (f ≫ t) (g ≫ t) k := by
  obtain ⟨a,b,ha,hb,r,w⟩ := e
  refine ⟨a,b,ha,hb,r,?_⟩
  rw [Category.assoc,← G.mulMap_commute ht,← Category.assoc,w,Category.assoc,
    G.mulMap_commute ht,Category.assoc]

lemma trans (e : Scaled G f g k) (u : Scaled G g h d) : Scaled G f h (k*d) := by
  obtain ⟨a,b,ha,hb,r,s⟩ := e
  obtain ⟨c,l,hc,hl,t,v⟩ := u
  refine ⟨a*c,b*l,mul_ne_zero ha hc,mul_ne_zero hb hl,?_,?_⟩
  · rw [toUnit_mul a c ha hc,toUnit_mul b l hb hl,r,t]; ac_rfl
  · rw [G.mulMap_mul,← Category.assoc,s,Category.assoc,← G.mulMap_mul,mul_comm a l,
      G.mulMap_mul,← Category.assoc,v,Category.assoc,← G.mulMap_mul,mul_comm c a]

lemma unique (e : Scaled G f g k) (u : Scaled G f g d) [Epi g] : k = d := by
  obtain ⟨a,b,ha,hb,r,s⟩ := e
  obtain ⟨c,l,hc,hl,t,v⟩ := u
  have he : a*l = c*b := by
    apply G.mulMap_injective
    rw [← cancel_epi g,G.mulMap_mul,G.mulMap_mul,← Category.assoc,← s,← Category.assoc g,← v,
      Category.assoc,Category.assoc,← G.mulMap_mul,← G.mulMap_mul,mul_comm b l]
  have he' : toUnit (a*l) (mul_ne_zero ha hl) = toUnit (c*b) (mul_ne_zero hc hb) :=
    Units.ext (congrArg (algebraMap (𝓞 E) E) he)
  rw [toUnit_mul a l ha hl,toUnit_mul c b hc hb,r,t,mul_assoc,mul_assoc,mul_comm (toUnit l hl)] at he'
  exact mul_right_cancel he'

end Scaled

variable {K : Type} [Field K] [Algebra K L] {G} (C : Comparisons K G)
namespace Comparisons

def num (σ τ : Gal(L/K)) : 𝓞 E := (C.exists_defect_num σ τ).choose

lemma num_ne (σ τ : Gal(L/K)) : C.num σ τ ≠ 0 := (C.exists_defect_num σ τ).choose_spec.1

lemma num_spec (σ τ : Gal(L/K)) : G.mulMap (C.num σ τ) ≫ C.back (σ*τ) =
    C.back τ ≫ C.back σ ≫ G.mulMap (C.m (σ*τ)) := (C.exists_defect_num σ τ).choose_spec.2

lemma den_ne (σ : Gal(L/K)) : (C.m σ : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr (C.pos σ).ne'

def defect (σ τ : Gal(L/K)) : Eˣ :=
  toUnit (C.num σ τ) (C.num_ne σ τ) / toUnit (C.m (σ*τ)) (C.den_ne _)

lemma scaled (σ τ : Gal(L/K)) : Scaled G (C.back τ ≫ C.back σ) (C.back (σ*τ)) (C.defect σ τ) := by
  refine ⟨_,_,C.num_ne σ τ,C.den_ne (σ*τ),(div_mul_cancel _ _).symm,?_⟩
  rw [Category.assoc,← C.num_spec,G.mulMap_commute (C.back_linear _)]

lemma cocycle (σ τ ρ : Gal(L/K)) : C.defect σ τ * C.defect (σ*τ) ρ =
    C.defect τ ρ * C.defect σ (τ*ρ) := by
  have a := ((C.scaled σ τ).precomp (C.back ρ)).trans (C.scaled (σ*τ) ρ)
  have b := ((C.scaled τ ρ).postcomp (C.back_linear σ)).trans (C.scaled σ (τ*ρ))
  rw [Category.assoc,← mul_assoc σ] at b
  have := C.back_epi (σ*τ*ρ)
  exact a.unique b

lemma scaled_powers (σ : Gal(L/K)) (n : ℕ) :
    Scaled G (C.back 1 ≫ End.of (C.back σ)^n) (C.back (σ^n))
      (∏ i ∈ Finset.range n, C.defect σ (σ^i)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,End.one_def,Category.comp_id,Finset.prod_range_zero]; exact .of_eq rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',End.mul_def,← Category.assoc,Finset.prod_range_succ]
    exact (ih.postcomp (C.back_linear σ)).trans (C.scaled σ (σ^n))

lemma scalar_as_product (σ : Gal(L/K)) {n : ℕ} (h : σ^n = 1) {b : 𝓞 E} (hb : b ≠ 0)
    (he : End.of (C.back σ)^n = G.mulMap b) :
    toUnit b hb = ∏ i ∈ Finset.range n, C.defect σ (σ^i) := by
  have := C.back_epi 1
  have s := C.scaled_powers σ n
  rw [h,he] at s
  exact Scaled.unique (.of_integral hb rfl) s

end Comparisons
end Scaled
#print axioms Comparisons.cocycle
#print axioms Comparisons.scalar_as_product
end TorsionFields.Geometry.CMModel
