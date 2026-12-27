import Research.Geometry.StalkFrobenius
import Research.InverseSpectrum
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Scheme-theoretic evaluation of the inverse primes of a section. Everything
here happens before completion. No embedding of a complete local ring or of its
residue extensions into a universal domain is needed. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory PrimeSpectrum IsLocalRing Filter
open ReturnComparison Rigidity.InverseSpectrum

variable {O : Type} [CommRing O] [IsLocalRing O] {X : Scheme.{0}} {y : X}
  {π : X ⟶ Spec (CommRingCat.of O)} {z : Spec (CommRingCat.of O) ⟶ X} {f : X ⟶ X}

/-- Evaluation on the section, at its specified reduction. -/
def sectionEval (z : Spec (CommRingCat.of O) ⟶ X) (y : X) (hy : z (closedPoint O) = y) :
    X.presheaf.stalk y →+* O :=
  (X.presheaf.stalkSpecializes (specializes_of_eq hy) ≫ Scheme.stalkClosedPointTo z).hom

lemma sp_sectionEval (hy : z (closedPoint O) = y) :
    sp (sectionEval z y hy) ≫ X.fromSpecStalk y = z := by
  subst y
  simpa only [sectionEval, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp,
    sp, CommRingCat.ofHom_hom] using Scheme.Spec_stalkClosedPointTo_fromSpecStalk z

instance sectionEval_isLocalHom (hy : z (closedPoint O) = y) :
    IsLocalHom (sectionEval z y hy) := by
  subst y
  simp only [sectionEval, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  infer_instance

lemma sectionEval_stalkBase (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) (a : O) :
    sectionEval z y hy (stalkBase π y a) = a := by
  suffices (sectionEval z y hy).comp (stalkBase π y) = RingHom.id O from RingHom.congr_fun this a
  apply sp_inj
  rw [sp_comp, sp_stalkBase, ← Category.assoc, sp_sectionEval, hz]
  exact (Spec.map_id _).symm

lemma sectionEval_loop (h : z ≫ f = z) (hy : z (closedPoint O) = y) (hf : f y = y) :
    (sectionEval z y hy).comp (loop f y hf) = sectionEval z y hy := by
  apply sp_inj
  rw [← cancel_mono (X.fromSpecStalk y), sp_comp, Category.assoc, loop_fromSpecStalk,
    ← Category.assoc, sp_sectionEval, h]

variable [IsDomain O]

/-- The section prime in the (uncompleted) local ring. -/
def sectionPrime (z : Spec (CommRingCat.of O) ⟶ X) (y : X) (hy : z (closedPoint O) = y) :
    PrimeSpectrum (X.presheaf.stalk y) :=
  ⟨RingHom.ker (sectionEval z y hy), RingHom.ker_isPrime _⟩

lemma sectionPrime_fixed (h : z ≫ f = z) (hy : z (closedPoint O) = y) (hf : f y = y) :
    comap (loop f y hf) (sectionPrime z y hy) = sectionPrime z y hy := by
  apply PrimeSpectrum.ext
  change RingHom.ker ((sectionEval z y hy).comp (loop f y hf)) = RingHom.ker (sectionEval z y hy)
  rw [sectionEval_loop h]

lemma notMem_sectionPrime (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) {a : O} (ha : a ≠ 0) :
    stalkBase π y a ∉ (sectionPrime z y hy).asIdeal := by
  change sectionEval z y hy (stalkBase π y a) ≠ 0
  rwa [sectionEval_stalkBase hz]

lemma sectionPrime_finite [Algebra O (X.presheaf.stalk y)]
    (ha : algebraMap O (X.presheaf.stalk y) = stalkBase π y)
    (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y) :
    Module.Finite O (X.presheaf.stalk y ⧸ (sectionPrime z y hy).asIdeal) := by
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_surjective
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨sectionEval z y hy a, ?_⟩
  rw [IsScalarTower.algebraMap_apply O (X.presheaf.stalk y), ha, Ideal.Quotient.algebraMap_eq]
  apply Ideal.Quotient.eq.mpr
  exact (RingHom.sub_mem_ker_iff _).mpr (sectionEval_stalkBase hz hy _)

/-- The actual field-valued point attached to a prime of the stalk. -/
def stalkPoint (P : PrimeSpectrum (X.presheaf.stalk y)) :
    Spec (CommRingCat.of P.asIdeal.ResidueField) ⟶ X :=
  sp (algebraMap (X.presheaf.stalk y) P.asIdeal.ResidueField) ≫ X.fromSpecStalk y

/-- Pointwise fixation is strictly the equality of evaluations, rather than
invariance of the prime ideal under contraction. -/
theorem stalkPoint_fixed_iff (hf : f y = y) (P : PrimeSpectrum (X.presheaf.stalk y)) :
    stalkPoint P ≫ f = stalkPoint P ↔ ∀ a, loop f y hf a - a ∈ P.asIdeal := by
  let e := algebraMap (X.presheaf.stalk y) P.asIdeal.ResidueField
  have he : RingHom.ker e = P.asIdeal := Ideal.ker_algebraMap_residueField _
  unfold stalkPoint
  rw [Category.assoc, ← loop_fromSpecStalk f y hf, ← Category.assoc, ← sp_comp, cancel_mono]
  constructor
  · intro h a
    rw [← he, RingHom.sub_mem_ker_iff]
    exact RingHom.congr_fun (sp_inj h) a
  · intro h
    apply congrArg sp
    exact RingHom.ext fun a => (RingHom.sub_mem_ker_iff e).mp (he.symm ▸ h a)

private lemma pow_fromSpecStalk (hf : f y = y) (n : ℕ) :
    sp (loop f y hf ^ n) ≫ X.fromSpecStalk y = X.fromSpecStalk y ≫ End.of f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, End.one_def, Category.comp_id]
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, sp_comp,
      Category.assoc, ih, ← Category.assoc, loop_fromSpecStalk, Category.assoc,
      pow_succ, End.mul_def]

variable (F : Type) [Field F] [Algebra O F] [IsFractionRing O F]

omit [IsLocalRing O] [IsDomain O] in
private lemma factor_equal_kernel {A L : Type} [CommRing A] [Field L]
    (e : A →+* O) (t : O →+* A) (ht : ∀ a, e (t a) = a)
    (g : A →+* L) (hg : RingHom.ker g = RingHom.ker e) :
    ∃ i : F →+* L, g = (i.comp (algebraMap O F)).comp e := by
  have hinj : Function.Injective (g.comp t) := by
    intro x y h
    have he := (RingHom.sub_mem_ker_iff g).mpr (show g (t x) = g (t y) from h)
    rw [hg, RingHom.sub_mem_ker_iff, ht, ht] at he
    exact he
  refine ⟨IsFractionRing.lift hinj, RingHom.ext fun a => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  rw [← RingHom.sub_mem_ker_iff, hg, RingHom.sub_mem_ker_iff, ht]

/-- Contraction to the section after `n` iterations gives a point over the generic
base whose `n`-th image is exactly the base extension of the generic section. -/
theorem stalkPoint_over_section (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y)
    (ho : f ≫ π = π) (hf : f y = y) {P : PrimeSpectrum (X.presheaf.stalk y)} {n : ℕ}
    (hn : (PrimeSpectrum.comap (loop f y hf))^[n] P = sectionPrime z y hy) :
    ∃ i : F →+* P.asIdeal.ResidueField,
      stalkPoint P ≫ π = sp i ≫ sp (algebraMap O F) ∧
      stalkPoint P ≫ End.of f ^ n = sp i ≫ sp (algebraMap O F) ≫ z := by
  let e := algebraMap (X.presheaf.stalk y) P.asIdeal.ResidueField
  rw [← comap_pow] at hn
  have hk : RingHom.ker (e.comp (loop f y hf ^ n)) = RingHom.ker (sectionEval z y hy) := by
    change (RingHom.ker e).comap _ = _
    rw [show RingHom.ker e = P.asIdeal from Ideal.ker_algebraMap_residueField _]
    exact congrArg PrimeSpectrum.asIdeal hn
  obtain ⟨i, hi⟩ := factor_equal_kernel F _ _ (sectionEval_stalkBase hz hy) _ hk
  have h : stalkPoint P ≫ End.of f ^ n = sp i ≫ sp (algebraMap O F) ≫ z := by
    change (sp e ≫ _) ≫ _ = _
    rw [Category.assoc, ← pow_fromSpecStalk hf, ← Category.assoc, ← sp_comp, hi,
      sp_comp, Category.assoc, sp_sectionEval, sp_comp, Category.assoc]
  refine ⟨i, ?_, h⟩
  have hov : (End.of f ^ n) ≫ π = π := by
    clear hn hk hi h
    induction n with
    | zero => rw [pow_zero, End.one_def, Category.id_comp]
    | succ n ih => rw [pow_succ, End.mul_def, Category.assoc, ih, ho]
  rw [← hov, ← Category.assoc, h, Category.assoc, Category.assoc, hz, Category.comp_id]

variable {ι : Type*} {l : Filter ι} {u : ι → (X ⟶ X)}

/-- Pointwise eventual fixation suffices, with a separate tail for each prime.
The resulting tail is uniform in all functions of the stalk at that prime. -/
theorem eventually_loop_of_fixing_inverse (hz : z ≫ π = 𝟙 _) (hy : z (closedPoint O) = y)
    (ho : f ≫ π = π) (hf : f y = y) (hu : ∀ i, u i y = y)
    (hfix : ∀ {L : Type} [Field L] (i : F →+* L) (Q : Spec (CommRingCat.of L) ⟶ X),
      Q ≫ π = sp i ≫ sp (algebraMap O F) → ∀ n : ℕ,
      Q ≫ End.of f ^ n = sp i ≫ sp (algebraMap O F) ≫ z → ∀ᶠ j in l, Q ≫ u j = Q)
    (P : PrimeSpectrum (X.presheaf.stalk y)) (hP : P ∈ inverseOrbit (loop f y hf) (sectionPrime z y hy)) :
    ∀ᶠ j in l, ∀ a, loop (u j) y (hu j) a - a ∈ P.asIdeal := by
  obtain ⟨n, hn⟩ := hP
  obtain ⟨i, hi, he⟩ := stalkPoint_over_section F hz hy ho hf hn
  exact (hfix i _ hi n he).mono fun j hj => (stalkPoint_fixed_iff (hu j) P).mp hj

#print axioms sectionPrime_fixed
#print axioms sectionPrime_finite
#print axioms stalkPoint_fixed_iff
#print axioms stalkPoint_over_section
#print axioms eventually_loop_of_fixing_inverse
end TorsionFields.Geometry.Disk
