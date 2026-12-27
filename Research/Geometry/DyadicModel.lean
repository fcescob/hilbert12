import Research.Geometry.DyadicExponent
import Research.Geometry.ZeroDim
import Mathlib.Algebra.CharZero.Infinite

noncomputable section
namespace TorsionFields.Geometry.Dyadic
open AlgebraicGeometry CategoryTheory NumberField IntermediateField Polynomial

/- The principal open `D(2X)` in the affine line over the rational integers. -/
private abbrev Poly := Polynomial (𝓞 ℚ)
private def denominator : Poly := 2 * X
private abbrev Coord := Localization.Away denominator
private def t : Coord := algebraMap Poly Coord X
private def constants : 𝓞 ℚ →+* Coord := (algebraMap Poly Coord).comp C

private lemma units : IsUnit (2 : Coord) ∧ IsUnit t := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Coord) denominator
  change IsUnit ((algebraMap Poly Coord) (2 * X)) at h
  rw [map_mul, map_ofNat, IsUnit.mul_iff] at h
  exact h

variable {R : Type} [CommRing R]

lemma base_ext (f g : 𝓞 ℚ →+* R) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm, map_intCast, map_intCast]

private lemma coord_ext {f g : Coord →+* R} (h : f t = g t) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers denominator)
  exact Polynomial.ringHom_ext (fun a ↦ RingHom.congr_fun (base_ext (f.comp constants)
    (g.comp constants)) a) h

private def evaluate (i : 𝓞 ℚ →+* R) (z : R) (hz : IsUnit z) (h2 : IsUnit (2 : R)) :
    Coord →+* R :=
  IsLocalization.Away.lift denominator (g := eval₂RingHom i z) (by
    rw [denominator, map_mul, map_ofNat]
    change IsUnit ((2 : R) * eval₂ i z X)
    rw [eval₂_X]
    exact h2.mul hz)

private lemma evaluate_t (i : 𝓞 ℚ →+* R) (z : R) (hz : IsUnit z) (h2 : IsUnit (2 : R)) :
    evaluate i z hz h2 t = z := by
  rw [evaluate, t, IsLocalization.Away.lift_eq]
  exact eval₂_X i z

private def power (a : Id ℚ) : Coord →+* Coord :=
  evaluate constants (t ^ exponent (Ideal.absNorm a.val)) (units.2.pow _) units.1

private lemma power_t (a : Id ℚ) : power a t = t ^ exponent (Ideal.absNorm a.val) :=
  evaluate_t _ _ _ _

private lemma power_one : power 1 = RingHom.id Coord := by
  apply coord_ext
  rw [power_t, Submonoid.coe_one, map_one, exponent_one, pow_one]
  rfl

private lemma power_mul (a b : Id ℚ) : power (a * b) = (power a).comp (power b) := by
  apply coord_ext
  rw [RingHom.comp_apply, power_t, power_t, map_pow, power_t, ← pow_mul,
    Submonoid.coe_mul, map_mul, exponent_mul (Ideal.absNorm_pos_of_nonZeroDivisors a).ne'
      (Ideal.absNorm_pos_of_nonZeroDivisors b).ne']

private abbrev projection := Spec.map (CommRingCat.ofHom constants)

private lemma projection_properties : Flat projection ∧ LocallyOfFiniteType projection := by
  have := IsOpenImmersion.of_isLocalization (S := Coord) denominator
  have : Flat (Spec.map (CommRingCat.ofHom (C : 𝓞 ℚ →+* Poly))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (𝓞 ℚ) Poly))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (C : 𝓞 ℚ →+* Poly))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType (𝓞 ℚ) Poly))
  rw [projection, constants, CommRingCat.ofHom_comp, Spec.map_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- On a nontrivial test algebra where two is invertible, a power map which
is a ring homomorphism has odd exponent: apply it to `-1`. Thus there is no
condition from the missing dyadic fiber, even for nonreduced test rings. -/
private lemma frobenius (v : Place ℚ) :
    FrobeniusAt projection (Spec.map (CommRingCat.ofHom (power (primeId v)))) v := by
  intro R _ _ _ F hF P _
  obtain ⟨p, rfl⟩ := Spec.map_surjective P
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply coord_ext
  change p.hom (power (primeId v) t) = F (p.hom t)
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  have hodd : Odd (norm v) := by
    by_contra hn
    have hz := hF (-1)
    rw [map_neg, map_one, (Nat.not_odd_iff_even.mp hn).neg_one_pow,
      neg_eq_iff_add_eq_zero, one_add_one_eq_two] at hz
    have hu := units.1.map p.hom
    rw [map_ofNat] at hu
    exact hu.ne_zero hz
  have hn : Ideal.absNorm (primeId v).val = norm v := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [power_t, hn, exponent_of_odd hodd, map_pow, hF]

/-- The multiplicative group over `ℤ[1/2]`, with fourth power at two. -/
def model : Model ℚ where
  X := Spec (CommRingCat.of Coord)
  π := projection
  flat := projection_properties.1
  finiteType := projection_properties.2
  ψ a := Spec.map (CommRingCat.ofHom (power a))
  over a := by
    rw [projection, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (base_ext _ _))
  one := by
    rw [power_one]
    exact Spec.map_id _
  mul a b := by rw [power_mul, CommRingCat.ofHom_comp, Spec.map_comp]
  frobenius := frobenius

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

private def fieldEval (z : Eˣ) : Coord →+* E :=
  evaluate ((algebraMap ℚ E).comp (algebraMap (𝓞 ℚ) ℚ)) z z.isUnit
    (isUnit_iff_ne_zero.mpr two_ne_zero)

private lemma fieldEval_t (z : Eˣ) : fieldEval z t = z := evaluate_t _ _ _ _

private def fieldPoint (z : Eˣ) : model.Pt E :=
  ⟨Spec.map (CommRingCat.ofHom (fieldEval z)), by
    change Spec.map _ ≫ projection = genericMap ℚ E
    rw [projection, genericMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (base_ext _ _))⟩

def point (z : ℂˣ) : model.Pt ℂ := fieldPoint z

theorem point_bijective : Function.Bijective point := by
  constructor
  · intro z w e
    have h : Spec.map (CommRingCat.ofHom (fieldEval z)) = Spec.map (CommRingCat.ofHom (fieldEval w)) :=
      congrArg Subtype.val e
    have he : fieldEval z = fieldEval w := CommRingCat.hom_ext_iff.mp (Spec.map_injective h)
    exact Units.val_injective ((fieldEval_t z).symm.trans ((RingHom.congr_fun he t).trans
      (fieldEval_t w)))
  · rintro ⟨P, _⟩
    change Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of Coord) at P
    obtain ⟨p, rfl⟩ := Spec.map_surjective P
    let z := (units.2.map p.hom).unit
    refine ⟨z, Subtype.ext (congrArg Spec.map (CommRingCat.hom_ext ?_))⟩
    exact coord_ext (fieldEval_t z)

theorem act_point (a : Id ℚ) (z : ℂˣ) :
    model.act a (point z) = point (z ^ exponent (Ideal.absNorm a.val)) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (fieldEval z)) ≫ Spec.map (CommRingCat.ofHom (power a)) =
    Spec.map (CommRingCat.ofHom (fieldEval _))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply coord_ext
  change fieldEval z (power a t) = fieldEval _ t
  rw [power_t, fieldEval_t, map_pow, fieldEval_t, Units.val_pow_eq_pow_val]

theorem pointField_point (z : ℂˣ) :
    model.pointField (point z) = IntermediateField.adjoin ℚ {(z : ℂ)} := by
  apply le_antisymm
  · let L := ℚ⟮(z : ℂ)⟯
    let x : L := ⟨z, mem_adjoin_simple_self ℚ (z : ℂ)⟩
    let u : Lˣ := Units.mk0 x (fun h ↦ z.ne_zero (congrArg Subtype.val h))
    apply (model.descends_iff _ _).mp
    refine ⟨fieldPoint u, Subtype.ext ?_⟩
    change Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (fieldEval u)) = Spec.map (CommRingCat.ofHom (fieldEval z))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply coord_ext
    change L.val (fieldEval u t) = fieldEval z t
    rw [fieldEval_t, fieldEval_t]
    rfl
  · apply adjoin_simple_le_iff.mpr
    apply subset_adjoin ℚ (model.coords (point z))
    refine ⟨⊤, by simp, (Scheme.ΓSpecIso (CommRingCat.of Coord)).inv.hom t, ?_⟩
    let i := CommRingCat.ofHom (fieldEval z)
    have et : (Spec.map i).appLE ⊤ ⊤ (by simp) = (Spec.map i).appTop :=
      (Spec.map i).appLE_eq_app
    change (((Scheme.ΓSpecIso _).inv ≫ (Spec.map i).appLE ⊤ ⊤ (by simp) ≫
      (Scheme.ΓSpecIso _).hom).hom t) = (z : ℂ)
    rw [et, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact fieldEval_t z

theorem one_le_dim : 1 ≤ model.dim := by
  apply (WithBot.one_le_iff_pos _).mpr
  by_contra! h
  have := model.finite_pt_of_dim_le_zero (F := ℂ) h
  have := Finite.of_injective point point_bijective.1
  let u (n : ℕ) := Units.mk0 ((n + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hu : Function.Injective u := fun m n e ↦
    Nat.succ.inj (Nat.cast_injective (congrArg Units.val e : (↑(m + 1 : ℕ) : ℂ) = ↑(n + 1 : ℕ)))
  have := Finite.of_injective u hu
  exact Infinite.false (α := ℕ) inferInstance

#print axioms model
#print axioms point
#print axioms point_bijective
#print axioms act_point
#print axioms pointField_point
#print axioms one_le_dim
end TorsionFields.Geometry.Dyadic
