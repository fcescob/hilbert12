import Research.Geometry.SplitChart
import Research.Geometry.FiniteGridGalois

/-! Generic restriction on a split residue disk. Properness supplies the integral
point; the special-fiber preimage of the center forces it into the disk. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Disk

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] (C : Y.SplitChart P ι v J)

lemma preimage_center : C.lift ⁻¹' {C.y} = {C.y} := by
  apply C.red.preimage_singleton
  have hy : C.π C.y = closedPoint ℤ_[p] :=
    congrArg (fun f : Spec (.of ℤ_[p]) ⟶ Spec (.of ℤ_[p]) => f (closedPoint ℤ_[p])) C.section_eq
  rw [hy]
  change (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

lemma preimage_center_pow (n : ℕ) :
    Y.baseEnd C.g (primeId v ^ n) ⁻¹' {C.y} = {C.y} := by
  induction n with
  | zero => rw [pow_zero, Y.baseEnd_one]; rfl
  | succ n ih =>
    rw [pow_succ', Y.baseEnd_mul]
    exact (congrArg (fun S => C.lift ⁻¹' S) ih).trans C.preimage_center

variable {F R : Type} [Field F] [CommRing R] [Algebra R F]

private lemma generic_postcomp (A : Spec (.of R) ⟶ pullback Y.π C.g) (a : Id K) :
    sp (algebraMap R F) ≫ (A ≫ Y.baseEnd C.g a) ≫ pullback.fst Y.π C.g =
      (sp (algebraMap R F) ≫ A ≫ pullback.fst Y.π C.g) ≫ Y.ψ a := by
  rw [Category.assoc, Y.baseEnd_fst, Category.assoc, Category.assoc]

variable [Algebra ℤ_[p] R]

section Uniqueness
variable [IsDomain R] [ValuationRing R] [IsFractionRing R F]

/-- Separatedness gives uniqueness before any condition on the center. -/
private lemma integral_ext {A B : Spec (.of R) ⟶ pullback Y.π C.g}
    (hA : A ≫ C.π = sp (algebraMap ℤ_[p] R)) (hB : B ≫ C.π = sp (algebraMap ℤ_[p] R))
    (h : sp (algebraMap R F) ≫ A ≫ pullback.fst Y.π C.g =
      sp (algebraMap R F) ≫ B ≫ pullback.fst Y.π C.g) : A = B := by
  let S : ValuativeCommSq C.π := ⟨R, F, sp (algebraMap R F) ≫ A, sp (algebraMap ℤ_[p] R),
    ⟨by rw [Category.assoc, hA]⟩⟩
  have he : sp (algebraMap R F) ≫ B = sp (algebraMap R F) ≫ A := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h]
    · rw [Category.assoc, Category.assoc, hA, hB]
  let s : S.commSq.LiftStruct := ⟨A, rfl, hA⟩
  let t : S.commSq.LiftStruct := ⟨B, he, hB⟩
  exact congrArg CommSq.LiftStruct.l ((IsSeparated.valuativeCriterion C.π S).elim s t)

end Uniqueness

variable [Algebra K F] [Algebra ℚ_[p] F]
  (i : D →ₐ[K] F) (hi : i.toRingHom = (algebraMap ℚ_[p] F).comp ι)

section LocalAut
omit [NumberField K]

include hi in
private lemma padicAut_fixes (σ : Gal(F/ℚ_[p])) (x : D) : σ (i x) = i x := by
  change σ (i.toRingHom x) = i.toRingHom x
  rw [hi, RingHom.comp_apply, σ.commutes]

/-- Regard a local automorphism as a `K`-automorphism using the given embedding,
without choosing an algebra structure on the base `ℚ_[p]`. -/
def padicAutOverK (σ : Gal(F/ℚ_[p])) : Gal(F/K) :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
    change σ (algebraMap K F x) = algebraMap K F x
    rw [← i.commutes, padicAut_fixes i hi σ]

@[simp] lemma padicAutOverK_apply (σ : Gal(F/ℚ_[p])) (x : F) :
    padicAutOverK i hi σ x = σ x := rfl

lemma padicAutOverK_comp (σ : Gal(F/ℚ_[p])) : (padicAutOverK i hi σ).toAlgHom.comp i = i :=
  AlgHom.ext (padicAut_fixes i hi σ)

end LocalAut

variable [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]
  [IsScalarTower ℤ_[p] R F]

include hi in
lemma generic_section (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra R F]
    [IsScalarTower ℤ_[p] R F] :
    sp (algebraMap R F) ≫ (sp (algebraMap ℤ_[p] R) ≫ C.z) ≫ pullback.fst Y.π C.g =
      (Y.change i P).val := by
  change _ = sp i.toRingHom ≫ P.val
  rw [Category.assoc, ← Category.assoc, ← sp_comp, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] F, sp_comp, Category.assoc, C.generic_eq,
    hi, sp_comp, Category.assoc]

include hi in
private lemma generic_base (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra R F]
    [IsScalarTower ℤ_[p] R F] :
    sp (algebraMap R F) ≫ sp (algebraMap ℤ_[p] R) ≫ C.g = genericMap K F := by
  rw [← (Y.change i P).property, ← C.generic_section i hi R]
  simp only [Category.assoc, pullback.condition, ← Category.assoc C.z, C.section_eq,
    Category.id_comp]

section Points
variable [IsLocalRing R]

/-- Restrict to the fraction field, then forget the local base. -/
def toGeneric (Q : CenteredPoint C.π C.y R) : Y.Pt F :=
  ⟨sp (algebraMap R F) ≫ Q.val ≫ pullback.fst Y.π C.g, by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Q.val,
      Q.property.1, C.generic_base i hi R]⟩

lemma toGeneric_ofSection [IsLocalHom (algebraMap ℤ_[p] R)] :
    C.toGeneric i hi (CenteredPoint.ofSection R C.section_eq rfl) = Y.change i P :=
  Subtype.ext (C.generic_section i hi R)

lemma toGeneric_postcomp (a : Y.returnSubmonoid P) (Q : CenteredPoint C.π C.y R) :
    C.toGeneric i hi (Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)) =
      Y.act a.val (C.toGeneric i hi Q) :=
  Subtype.ext (C.generic_postcomp Q.val a.val)

/-- Naturality for any compatible pair of automorphisms, in particular the
integral and field actions of a local Galois element. -/
lemma toGeneric_aut (σ : Gal(F/K)) (τ : R ≃ₐ[ℤ_[p]] R)
    (hστ : ∀ r, σ (algebraMap R F r) = algebraMap R F (τ r))
    (Q : CenteredPoint C.π C.y R) :
    C.toGeneric i hi (Q.baseChange τ.toAlgHom) = Y.change σ.toAlgHom (C.toGeneric i hi Q) := by
  have h : (algebraMap R F).comp τ.toAlgHom.toRingHom =
      σ.toAlgHom.toRingHom.comp (algebraMap R F) := RingHom.ext fun r => (hστ r).symm
  apply Subtype.ext
  change sp (algebraMap R F) ≫ (sp τ.toAlgHom.toRingHom ≫ Q.val) ≫ pullback.fst Y.π C.g =
    sp σ.toAlgHom.toRingHom ≫ sp (algebraMap R F) ≫ Q.val ≫ pullback.fst Y.π C.g
  rw [Category.assoc, ← Category.assoc, ← sp_comp, h, sp_comp, Category.assoc]

end Points

variable [IsDomain R] [ValuationRing R] [IsFractionRing R F]

lemma toGeneric_injective : Function.Injective (C.toGeneric (R := R) i hi) := by
  intro Q Q' h
  exact Subtype.ext (C.integral_ext Q.property.1 Q'.property.1 (congrArg Subtype.val h))

lemma toGeneric_act_iff (a : Id K) (Q : CenteredPoint C.π C.y R) :
    Y.act a (C.toGeneric i hi Q) = Y.change i P ↔
      Q.val ≫ Y.baseEnd C.g a = sp (algebraMap ℤ_[p] R) ≫ C.z := by
  rw [Subtype.ext_iff, ← C.generic_section i hi R]
  change (sp (algebraMap R F) ≫ Q.val ≫ pullback.fst Y.π C.g) ≫ Y.ψ a = _ ↔ _
  rw [← C.generic_postcomp]
  exact ⟨C.integral_ext (by rw [Category.assoc, Y.baseEnd_snd, Q.property.1])
    (by rw [Category.assoc, C.section_eq, Category.comp_id]), fun h => by rw [h]⟩

variable [IsProper Y.π]

include hi in
private lemma exists_integral (Q : Y.Pt F) :
    ∃ A : Spec (.of R) ⟶ pullback Y.π C.g, A ≫ C.π = sp (algebraMap ℤ_[p] R) ∧
      sp (algebraMap R F) ≫ A ≫ pullback.fst Y.π C.g = Q.val := by
  let S : ValuativeCommSq Y.π := ⟨R, F, Q.val, sp (algebraMap ℤ_[p] R) ≫ C.g,
    ⟨Q.property.trans (C.generic_base i hi R).symm⟩⟩
  have hp : IsProper Y.π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  obtain ⟨t⟩ := hp.1.1.1 S
  refine ⟨pullback.lift t.default.l (sp (algebraMap ℤ_[p] R)) t.default.fac_right,
    pullback.lift_snd .., ?_⟩
  rw [pullback.lift_fst]
  exact t.default.fac_left

variable [IsLocalHom (algebraMap ℤ_[p] R)]

/-- The asserted preimage is a condition on scheme points, not on residue-field
coordinates. It is automatic for every power of the split prime. -/
lemma exists_toGeneric_of_act {a : Id K} (ha : Y.baseEnd C.g a ⁻¹' {C.y} = {C.y})
    {Q : Y.Pt F} (hQ : Y.act a Q = Y.change i P) :
    ∃ q : CenteredPoint C.π C.y R, C.toGeneric i hi q = Q := by
  obtain ⟨A, hA, hg⟩ := C.exists_integral (R := R) i hi Q
  have he : A ≫ Y.baseEnd C.g a = sp (algebraMap ℤ_[p] R) ≫ C.z := by
    apply C.integral_ext (F := F) (by rw [Category.assoc, Y.baseEnd_snd, hA])
      (by rw [Category.assoc, C.section_eq, Category.comp_id])
    rw [C.generic_postcomp, hg, C.generic_section i hi R]
    exact congrArg Subtype.val hQ
  refine ⟨⟨A, hA, ?_⟩, Subtype.ext hg⟩
  change A (closedPoint R) ∈ ({C.y} : Set _)
  rw [← ha]
  change (A ≫ Y.baseEnd C.g a) (closedPoint R) = C.y
  rw [he]
  exact (CenteredPoint.ofSection R C.section_eq rfl).property.2

lemma exists_toGeneric_of_act_pow (n : ℕ) {Q : Y.Pt F}
    (hQ : Y.act (primeId v ^ n) Q = Y.change i P) :
    ∃ q : CenteredPoint C.π C.y R, C.toGeneric i hi q = Q :=
  C.exists_toGeneric_of_act i hi (C.preimage_center_pow n) hQ

variable (R)

/-- Generic and centered preimages agree, including over a field where some
geometric inverse points may not be rational. -/
def fiberEquiv (a : Id K) (ha : Y.baseEnd C.g a ⁻¹' {C.y} = {C.y}) :
    {q : CenteredPoint C.π C.y R // q.val ≫ Y.baseEnd C.g a = sp (algebraMap ℤ_[p] R) ≫ C.z} ≃
      {Q : Y.Pt F // Y.act a Q = Y.change i P} := by
  refine Equiv.ofBijective (fun q => ⟨C.toGeneric i hi q.val,
    (C.toGeneric_act_iff i hi a q.val).mpr q.property⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext (C.toGeneric_injective i hi (congrArg Subtype.val h))
  · intro Q
    obtain ⟨q, hq⟩ := C.exists_toGeneric_of_act (R := R) i hi ha Q.property
    exact ⟨⟨q, (C.toGeneric_act_iff i hi a q).mp (by rw [hq, Q.property])⟩, Subtype.ext hq⟩

abbrev firstFiberEquiv :
    {q : CenteredPoint C.π C.y R // q.val ≫ C.lift = sp (algebraMap ℤ_[p] R) ≫ C.z} ≃
      {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P} :=
  C.fiberEquiv R i hi (primeId v) C.preimage_center

lemma firstFiberEquiv_apply
    (q : {q : CenteredPoint C.π C.y R // q.val ≫ C.lift = sp (algebraMap ℤ_[p] R) ≫ C.z}) :
    (C.firstFiberEquiv R i hi q).val = C.toGeneric i hi q.val := rfl

lemma firstFiberEquiv_symm_toGeneric (Q : {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P}) :
    C.toGeneric i hi ((C.firstFiberEquiv R i hi).symm Q).val = Q.val :=
  congrArg Subtype.val ((C.firstFiberEquiv R i hi).apply_symm_apply Q)

lemma firstFiberEquiv_symm_act (a : Y.returnSubmonoid P)
    (Q : {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P}) :
    ((C.firstFiberEquiv R i hi).symm (Y.actOnFiber (primeId v)
      (show Y.act a.val (Y.change i P) = Y.change i P from (Y.changeReturn P i a).property) Q)).val =
      ((C.firstFiberEquiv R i hi).symm Q).val.postcomp (Y.baseEnd_snd C.g a.val)
        (C.closed_fixed a) := by
  apply C.toGeneric_injective i hi
  rw [C.toGeneric_postcomp, C.firstFiberEquiv_symm_toGeneric, C.firstFiberEquiv_symm_toGeneric]
  rfl

lemma firstFiberEquiv_symm_aut (σ : Gal(F/ℚ_[p])) (τ : R ≃ₐ[ℤ_[p]] R)
    (hστ : ∀ r, σ (algebraMap R F r) = algebraMap R F (τ r))
    (Q : {Q : Y.Pt F // Y.act (primeId v) Q = Y.change i P}) :
    ((C.firstFiberEquiv R i hi).symm ⟨Y.change (padicAutOverK i hi σ).toAlgHom Q.val, by
      rw [← Y.change_act, Q.property, ← Y.change_comp, padicAutOverK_comp]⟩).val =
      ((C.firstFiberEquiv R i hi).symm Q).val.baseChange τ.toAlgHom := by
  apply C.toGeneric_injective i hi
  rw [C.toGeneric_aut i hi (padicAutOverK i hi σ) τ hστ,
    C.firstFiberEquiv_symm_toGeneric, C.firstFiberEquiv_symm_toGeneric]

#print axioms toGeneric_ofSection
#print axioms toGeneric_injective
#print axioms exists_toGeneric_of_act_pow
#print axioms firstFiberEquiv
#print axioms firstFiberEquiv_symm_act
#print axioms firstFiberEquiv_symm_aut
end TorsionFields.Geometry.Model.SplitChart
