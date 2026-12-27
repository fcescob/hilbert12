import Research.Geometry.Line
import Research.Geometry.Coordinates
import Research.Geometry.IdealAction
import Research.Geometry.Statement
import Research.ProperChebyshev

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IntermediateField Polynomial
open Rigidity.ProperRealization

variable {K : Type} [Field K] [NumberField K]

/-- For an injectively parametrized family of points preserved by the primes,
finite orbit amounts to containment in a finite prime-stable set of parameters. -/
theorem Model.finiteOrbit_iff_prime [Algebra K ℂ] (Y : Model K) {A : Type*}
    (i : A → Y.Pt ℂ) (hi : Function.Injective i) (f : Place K → A → A)
    (hf : ∀ v x, Y.act (primeId v) (i x) = i (f v x)) (x : A) :
    Y.FiniteOrbit (i x) ↔ ∃ T : Set A, T.Finite ∧ x ∈ T ∧ ∀ y ∈ T, ∀ v, f v y ∈ T := by
  constructor
  · intro h
    refine ⟨i ⁻¹' Set.range (fun a => Y.act a (i x)), Set.Finite.preimage hi.injOn h,
      ⟨1, Y.act_one _⟩, ?_⟩
    rintro y ⟨a, ha⟩ v
    refine ⟨a * primeId v, ?_⟩
    dsimp only at ha ⊢
    rw [Y.act_mul, ha, hf]
  · rintro ⟨T, hT, hx, hs⟩
    apply (hT.image i).subset
    rintro _ ⟨a, rfl⟩
    induction a using Id.induction with
    | one => exact ⟨x, hx, (Y.act_one _).symm⟩
    | step b v ih =>
      obtain ⟨y, hy, he⟩ := ih
      refine ⟨f v y, hs y hy v, ?_⟩
      dsimp only at he ⊢
      rw [Y.act_mul, ← he, hf]

namespace Line
section Atlas
variable {A F : Type} [CommRing A] [Field F] (L : Line A)

/-- The value `none` is the origin of the chart at infinity. -/
def chartPoint (i : A →+* F) : Option F → (affine F ⟶ L.X)
  | none => L.rightPt i 0
  | some z => L.leftPt i z

private lemma polyPoint_base (i : A →+* F) (s : F) :
    polyPoint i s ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X])) =
      Spec.map (CommRingCat.ofHom i) := by
  rw [polyPoint, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => eval₂_C i s))

lemma chartPoint_base (i : A →+* F) (x : Option F) :
    L.chartPoint i x ≫ L.π = Spec.map (CommRingCat.ofHom i) := by
  cases x with
  | none => rw [chartPoint, rightPt, Category.assoc, L.right, polyPoint_base]
  | some z => rw [chartPoint, leftPt, Category.assoc, L.left, polyPoint_base]

lemma chartPoint_injective (i : A →+* F) : Function.Injective (L.chartPoint i) := by
  rintro (_ | s) (_ | t) h
  · rfl
  · have := (L.cross F i t 0).mp h.symm
    simp at this
  · have := (L.cross F i s 0).mp h
    simp at this
  · have e : polyPoint i s = polyPoint i t := (cancel_mono L.l).mp h
    have g : eval₂RingHom i s = eval₂RingHom i t :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    have he : eval₂ i s Polynomial.X = eval₂ i t Polynomial.X :=
      DFunLike.congr_fun g Polynomial.X
    rw [eval₂_X, eval₂_X] at he
    exact congrArg some he

private lemma factor_chart (i : A →+* F) (P : affine F ⟶ L.X)
    (hP : P ≫ L.π = Spec.map (CommRingCat.ofHom i))
    (j : affine A[X] ⟶ L.X) [IsOpenImmersion j]
    (hj : j ≫ L.π = Spec.map (CommRingCat.ofHom C)) (x : affine F) (hx : P x ∈ Set.range j) :
    ∃ s : F, polyPoint i s ≫ j = P := by
  have hr : Set.range P ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  let g := IsOpenImmersion.lift j P hr
  let f : A[X] →+* F := (Spec.preimage g).hom
  have hf : Spec.map (CommRingCat.ofHom f) ≫ j = P := by
    change Spec.map (Spec.preimage g) ≫ j = P
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac ..
  have he : Spec.map (CommRingCat.ofHom C ≫ CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom i) := by
    rw [Spec.map_comp, ← hj, ← Category.assoc, hf, hP]
  have hc : f.comp C = i := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  let s := f Polynomial.X
  have h : eval₂RingHom i s = f := by
    apply Polynomial.ringHom_ext
    · intro a
      exact (eval₂_C i s).trans (DFunLike.congr_fun hc.symm a)
    · exact eval₂_X i s
  exact ⟨s, by rw [polyPoint, h, hf]⟩

lemma exists_chartPoint (i : A →+* F) (P : affine F ⟶ L.X)
    (hP : P ≫ L.π = Spec.map (CommRingCat.ofHom i)) : ∃ x, L.chartPoint i x = P := by
  let x : affine F := default
  have hx : P x ∈ Set.range L.l ∪ Set.range L.r := by rw [L.cover]; trivial
  rcases hx with hl | hr
  · obtain ⟨s, hs⟩ := L.factor_chart i P hP L.l L.left x hl
    exact ⟨some s, hs⟩
  · obtain ⟨t, ht⟩ := L.factor_chart i P hP L.r L.right x hr
    by_cases h : t = 0
    · subst t
      exact ⟨none, ht⟩
    · exact ⟨some t⁻¹, ((L.cross F i t⁻¹ t).mpr (inv_mul_cancel₀ h)).trans ht⟩

end Atlas

variable (L : Line (𝓞 K)) (Y : Model K) (e : L.X ≅ Y.X) (he : e.hom ≫ Y.π = L.π)
variable {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]

private abbrev coeffMap (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] :=
  (algebraMap K F).comp (algebraMap (𝓞 K) K)

/-- The projective coordinate parametrization on the generic fibre of the given model. -/
def point (x : Option F) : Y.Pt F :=
  ⟨L.chartPoint (coeffMap K F) x ≫ e.hom, by
    rw [Category.assoc, he, L.chartPoint_base]; rfl⟩

theorem point_bijective : Function.Bijective (L.point Y e he (F := F)) := by
  constructor
  · intro x y h
    exact L.chartPoint_injective _ ((cancel_mono e.hom).mp (congrArg Subtype.val h))
  · intro P
    have h : (P.val ≫ e.inv) ≫ L.π = genericMap K F := by
      rw [← he, Category.assoc, Iso.inv_hom_id_assoc, P.property]
    obtain ⟨x, hx⟩ := L.exists_chartPoint (coeffMap K F) (P.val ≫ e.inv) h
    refine ⟨x, Subtype.ext ?_⟩
    change L.chartPoint (coeffMap K F) x ≫ e.hom = P.val
    rw [hx, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem change_point (j : F →ₐ[K] E) (x : Option F) :
    Y.change j (L.point Y e he x) = L.point Y e he (x.map j) := by
  have h (s : F) : Spec.map (CommRingCat.ofHom j.toRingHom) ≫ polyPoint (coeffMap K F) s =
      polyPoint (coeffMap K E) (j s) := by
    rw [polyPoint, polyPoint, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change j (eval₂ (coeffMap K F) s (C a)) = eval₂ (coeffMap K E) (j s) (C a)
      rw [eval₂_C, eval₂_C]
      exact j.commutes _
    · change j (eval₂ (coeffMap K F) s Polynomial.X) = eval₂ (coeffMap K E) (j s) Polynomial.X
      rw [eval₂_X, eval₂_X]
  apply Subtype.ext
  cases x <;> simp only [Model.change, point, chartPoint, leftPt, rightPt, Option.map,
    ← Category.assoc, h, map_zero]

/-- Polynomial action on all field-valued points, including infinity. -/
theorem act_point (v : Place K) {P : (𝓞 K)[X]} {n : ℕ} (hP : P ≠ 0) (hn : 0 < n)
    (h : L.Extends P n (e.hom ≫ Y.ψ (primeId v) ≫ e.inv)) (x : Option F) :
    Y.act (primeId v) (L.point Y e he x) =
      L.point Y e he (x.map fun s => P.eval₂ (coeffMap K F) s) := by
  let i := coeffMap K F
  have hi : Function.Injective i :=
    (algebraMap K F).injective.comp RingOfIntegers.coe_injective
  have ha : L.chartPoint i x ≫ (e.hom ≫ Y.ψ (primeId v) ≫ e.inv) =
      L.chartPoint i (x.map fun s => P.eval₂ i s) := by
    cases x with
    | some s => exact h.left F i s
    | none =>
      refine h.right F i 0 0 ?_ ?_
      · rw [eval₂_at_zero, coeff_zero_reverse, isUnit_iff_ne_zero, map_ne_zero_iff i hi]
        exact leadingCoeff_ne_zero.mpr hP
      · rw [zero_mul, zero_pow hn.ne']
  apply Subtype.ext
  change (L.chartPoint i x ≫ e.hom) ≫ Y.ψ (primeId v) =
    L.chartPoint i (x.map fun s => P.eval₂ i s) ≫ e.hom
  rw [← ha, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable [Algebra K ℂ]

/-- Descent is exactly descent of the projective coordinate, because the atlas
parametrization is bijective and natural under field extension. -/
theorem pointField_le_iff (x : Option ℂ) (M : IntermediateField K ℂ) :
    Y.pointField (L.point Y e he x) ≤ M ↔ ∃ y : Option M, y.map M.val = x := by
  rw [← Y.descends_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨y, rfl⟩ := (L.point_bijective Y e he).surjective Q
    rw [L.change_point] at hQ
    exact ⟨y, (L.point_bijective Y e he).injective hQ⟩
  · rintro ⟨y, rfl⟩
    exact ⟨L.point Y e he y, L.change_point Y e he _ _⟩

theorem pointField_none : Y.pointField (L.point Y e he (none : Option ℂ)) = ⊥ :=
  bot_unique ((L.pointField_le_iff Y e he _ _).mpr ⟨none, rfl⟩)

theorem pointField_some (z : ℂ) : Y.pointField (L.point Y e he (some z)) = K⟮z⟯ := by
  apply le_antisymm
  · exact (L.pointField_le_iff Y e he _ _).mpr ⟨some ⟨z, mem_adjoin_simple_self K z⟩, rfl⟩
  · apply adjoin_simple_le_iff.mpr
    obtain ⟨(_ | y), hy⟩ := (L.pointField_le_iff Y e he (some z) _).mp le_rfl
    · contradiction
    have hm := y.property
    rw [show (y : ℂ) = z from Option.some.inj hy] at hm
    exact hm

/-- Infinity contributes only the base field; adjoining the affine parameters
of finite orbits suffices whenever those parameters are algebraic. -/
theorem finiteField_eq_adjoin (S : Set ℂ)
    (hS : ∀ z, Y.FiniteOrbit (L.point Y e he (some z)) ↔ z ∈ S)
    (hI : ∀ z ∈ S, _root_.IsIntegral K z) : Y.finiteField = adjoin K S := by
  apply le_antisymm
  · apply (Y.fieldOf_le_iff _ _).mpr
    intro P _ hP
    obtain ⟨(_ | z), rfl⟩ := (L.point_bijective Y e he).surjective P
    · rw [L.pointField_none]
      exact bot_le
    · rw [L.pointField_some, adjoin_simple_le_iff]
      exact subset_adjoin K _ ((hS z).mp hP)
  · apply adjoin_le_iff.mpr
    intro z hz
    have hd : Y.Defined (L.point Y e he (some z)) := by
      rw [Y.defined_iff, L.pointField_some]
      exact adjoin.finiteDimensional (hI z hz)
    have hl := (Y.fieldOf_le_iff Y.FiniteOrbit Y.finiteField).mp le_rfl _ hd ((hS z).mpr hz)
    rw [L.pointField_some, adjoin_simple_le_iff] at hl
    exact hl

omit [Algebra K ℂ] in
private lemma norm_gt_one (v : Place K) : 1 < norm v := by
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [norm, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma exists_norm_gt_one (K : Type) [Field K] [NumberField K] : ∃ v : Place K, 1 < norm v := by
  obtain ⟨p, hp, hprime⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  exact ⟨⟨p, hprime, hp⟩, norm_gt_one _⟩

omit [NumberField K] in
private lemma integral_torsion {t : ℂ} (ht : IsOfFinOrder t) : _root_.IsIntegral K t := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

section Dickson
variable (h : ∀ v : Place K, L.Extends (dickson 1 (1 : 𝓞 K) (norm v)) (norm v)
  (e.hom ≫ Y.ψ (primeId v) ≫ e.inv))

include h in
theorem finiteOrbit_dickson_iff (x : Option ℂ) :
    Y.FiniteOrbit (L.point Y e he x) ↔
      x = none ∨ ∃ t : ℂ, IsOfFinOrder t ∧ x = some (t + t⁻¹) := by
  rw [← ChebyshevLine.finiteOrbit_iff (q := fun v : Place K => norm v) (exists_norm_gt_one K)]
  refine Y.finiteOrbit_iff_prime (L.point Y e he) (L.point_bijective Y e he).injective
    (fun v => ChebyshevLine.onLine (norm v)) ?_ x
  intro v y
  have hp : dickson 1 (1 : 𝓞 K) (norm v) ≠ 0 := by
    intro hz
    have h₂ := dickson_one_one_eval_add_inv (1 : 𝓞 K) 1 (one_mul _) (norm v)
    rw [hz, eval_zero, one_pow] at h₂
    norm_num at h₂
  rw [L.act_point Y e he v hp (Nat.zero_lt_of_lt (norm_gt_one v)) (h v)]
  simp only [eval₂_eq_eval_map, map_dickson, map_one, ChebyshevLine.onLine]

include he h in
theorem finiteField_dickson : Y.finiteField = realCyclotomic K := by
  unfold realCyclotomic
  apply L.finiteField_eq_adjoin Y e he
  · intro z
    simp [L.finiteOrbit_dickson_iff Y e he h]
  · rintro _ ⟨t, ht, rfl⟩
    have hi := integral_torsion (K := K) ht
    exact hi.add hi.inv

end Dickson

section Power
variable (h : ∀ v : Place K, L.Extends (Polynomial.X ^ norm v) (norm v)
  (e.hom ≫ Y.ψ (primeId v) ≫ e.inv))

include h in
theorem finiteOrbit_pow_iff (z : ℂ) :
    Y.FiniteOrbit (L.point Y e he (some z)) ↔ z = 0 ∨ IsOfFinOrder z := by
  let i (x : ℂ) := L.point Y e he (some x)
  have hi : Function.Injective i := (L.point_bijective Y e he).injective.comp (Option.some_injective _)
  have hf (v : Place K) (x : ℂ) : Y.act (primeId v) (i x) = i (x ^ norm v) := by
    unfold i
    rw [L.act_point Y e he v (pow_ne_zero _ X_ne_zero) (Nat.zero_lt_of_lt (norm_gt_one v)) (h v)]
    rw [Option.map_some, eval₂_pow, eval₂_X]
  refine (Y.finiteOrbit_iff_prime i hi (fun v x => x ^ norm v) hf z).trans ?_
  constructor
  · rintro ⟨T, hT, hz, hs⟩
    by_cases h₀ : z = 0
    · exact Or.inl h₀
    obtain ⟨v, hv⟩ := exists_norm_gt_one K
    have hm (n : ℕ) : z ^ (norm v ^ n) ∈ T := by
      induction n with
      | zero => simpa using hz
      | succ n ih => rw [pow_succ, pow_mul]; exact hs _ ih v
    obtain ⟨a, b, hab, heq⟩ := hT.exists_lt_map_eq_of_forall_mem hm
    have hlt := pow_right_strictMono₀ hv hab
    refine Or.inr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt hlt, ?_⟩)
    rw [pow_sub₀ z h₀ hlt.le, heq, mul_inv_cancel₀ (pow_ne_zero _ h₀)]
  · rintro (rfl | hz)
    · refine ⟨{0}, Set.finite_singleton _, rfl, ?_⟩
      rintro _ rfl v
      exact zero_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt (norm_gt_one v)))
    · let f (k : Fin (orderOf z)) := z ^ k.val
      have hm (n : ℕ) : z ^ n ∈ Set.range f :=
        ⟨⟨n % orderOf z, Nat.mod_lt n hz.orderOf_pos⟩, pow_mod_orderOf ..⟩
      refine ⟨Set.range f, Set.finite_range _, by simpa using hm 1, ?_⟩
      rintro _ ⟨k, rfl⟩ v
      unfold f
      rw [← pow_mul]
      exact hm _

include he h in
theorem finiteField_pow : Y.finiteField = adjoin K {z : ℂ | IsOfFinOrder z} := by
  have hi (z : ℂ) (hz : z = 0 ∨ IsOfFinOrder z) : _root_.IsIntegral K z := by
    rcases hz with rfl | hz
    · exact isIntegral_zero
    · exact integral_torsion hz
  rw [L.finiteField_eq_adjoin Y e he {z : ℂ | z = 0 ∨ IsOfFinOrder z}
    (L.finiteOrbit_pow_iff Y e he h) hi]
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro _ (rfl | hz)
    · exact zero_mem _
    · exact subset_adjoin K _ hz
  · exact fun _ hz => subset_adjoin K _ (Or.inr hz)

end Power
end Line
end TorsionFields.Geometry

#print axioms TorsionFields.Geometry.Model.finiteOrbit_iff_prime
#print axioms TorsionFields.Geometry.Line.point_bijective
#print axioms TorsionFields.Geometry.Line.pointField_some
#print axioms TorsionFields.Geometry.Line.finiteOrbit_dickson_iff
#print axioms TorsionFields.Geometry.Line.finiteField_dickson
#print axioms TorsionFields.Geometry.Line.finiteField_pow
