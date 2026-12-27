import Research.Geometry.PointFiber
import Research.Geometry.StableImage

/-! Uniform bounds for geometric fibers and the exponent over the stable image. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IntermediateField

/-- Dedekind independence survives restriction to module generators, since all the
characters under consideration agree on the coefficient ring. -/
private lemma card_of_generators {R S F ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Finite ι] (b : Finset S) (hb : Submodule.span R (b : Set S) = ⊤)
    (p : R →+* F) (g : ι → S →+* F) (hinj : Function.Injective g)
    (hg : ∀ i r, g i (algebraMap R S r) = p r) : Nat.card ι ≤ b.card := by
  have h : LinearIndependent F (fun i : ι => (g i : S → F)) :=
    (linearIndependent_monoidHom S F).comp (fun i => (g i).toMonoidHom)
      (RingHom.toMonoidHom_injective.comp hinj)
  have he : LinearIndependent F (fun i : ι => fun x : b => g i x) := by
    apply linearIndependent_iff'.mpr
    intro t c hc
    apply linearIndependent_iff'.mp h t c
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hx : x ∈ Submodule.span R (b : Set S) := hb.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hc (⟨x, hx⟩ : b)
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, zero_add]
    | smul a x _ hx =>
      simp only [Algebra.smul_def, map_mul, hg]
      calc
        _ = p a * ∑ i ∈ t, c i * g i x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
        _ = 0 := by rw [hx, mul_zero]
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi, Fintype.card_coe] using he.fintype_card_le_finrank

section Fiber
universe u
variable {F : Type u} [Field F] {X Z : Scheme.{u}}

private def pointEval (P : Spec (CommRingCat.of F) ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(X, U) ⟶ CommRingCat.of F :=
  P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom

private lemma pointEval_fromSpec (P : Spec (CommRingCat.of F) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : Spec.map (pointEval P U h) ≫ hU.fromSpec = P := by
  rw [pointEval, Spec.map_comp_assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

private lemma pointEval_comp (f : X ⟶ Z) (U : Z.Opens)
    (P : Spec (CommRingCat.of F) ⟶ Z) (Q : Spec (CommRingCat.of F) ⟶ X) (e : Q ≫ f = P)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ f ⁻¹ᵁ U) :
    f.app U ≫ pointEval Q (f ⁻¹ᵁ U) hQ = pointEval P U hP := by
  subst P
  rw [pointEval, pointEval, ← Category.assoc, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]

private theorem affine_point_fiber_bound (f : X ⟶ Z) [IsFinite f] {U : Z.Opens}
    (hU : IsAffineOpen U) : ∃ n : ℕ, ∀ {F : Type u} [Field F] (P : Spec (CommRingCat.of F) ⟶ Z),
      ⊤ ≤ P ⁻¹ᵁ U → Nat.card {Q : Spec (CommRingCat.of F) ⟶ X // Q ≫ f = P} ≤ n := by
  let : Algebra Γ(Z, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Z, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := Γ(Z, U)) (M := Γ(X, f ⁻¹ᵁ U))
  refine ⟨b.card, ?_⟩
  intro F _ P hP
  let T := {Q : Spec (CommRingCat.of F) ⟶ X // Q ≫ f = P}
  have : Finite T := finite_point_fiber f P
  have hQ (Q : T) : ⊤ ≤ Q.val ⁻¹ᵁ f ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, Q.property]
    exact hP
  let g (Q : T) := pointEval Q.val (f ⁻¹ᵁ U) (hQ Q)
  refine card_of_generators b hb (pointEval P U hP).hom (fun Q => (g Q).hom) ?_ ?_
  · intro Q R he
    have e : g Q = g R := CommRingCat.hom_ext he
    apply Subtype.ext
    exact (pointEval_fromSpec Q.val (hU.preimage f) (hQ Q)).symm.trans
      ((congrArg (fun φ => Spec.map φ ≫ (hU.preimage f).fromSpec) e).trans
        (pointEval_fromSpec R.val (hU.preimage f) (hQ R)))
  · exact fun Q r => ConcreteCategory.congr_hom (pointEval_comp f U P Q.val Q.property hP (hQ Q)) r

/-- A finite map to a quasi-compact target has uniformly bounded fibers on
field-valued points. The bound is independent even of the test field. -/
theorem exists_point_fiber_bound (f : X ⟶ Z) [IsFinite f] [CompactSpace Z] :
    ∃ n : ℕ, ∀ {F : Type u} [Field F] (P : Spec (CommRingCat.of F) ⟶ Z),
      Nat.card {Q : Spec (CommRingCat.of F) ⟶ X // Q ≫ f = P} ≤ n := by
  choose U hU hx _ using fun x : Z =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set Z))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let n (x : Z) := (affine_point_fiber_bound f (hU x)).choose
  refine ⟨s.sup n, ?_⟩
  intro F _ P
  let y : Spec (CommRingCat.of F) := default
  obtain ⟨x, hxs, hPx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (P y)))
  refine le_trans ((affine_point_fiber_bound f (hU x)).choose_spec P ?_) (Finset.le_sup (f := n) hxs)
  intro z _
  rw [Subsingleton.elim z y]
  exact hPx

end Fiber

namespace Model
variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- Only the generic endomorphism needs to be finite. -/
theorem exists_act_fiber_bound_of_isFinite (a : Id K) [IsFinite (Y.genericEnd a)] :
    ∃ n : ℕ, ∀ {F : Type} [Field F] [Algebra K F] (P : Y.Pt F), (Y.act a ⁻¹' {P}).ncard ≤ n := by
  have : CompactSpace Y.genericFiber :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd Y.π (genericMap K K))
  obtain ⟨n, hn⟩ := exists_point_fiber_bound (Y.genericEnd a)
  refine ⟨n, ?_⟩
  intro F _ _ P
  have := finite_point_fiber (Y.genericEnd a) (Y.genericPoint P)
  have h (Q : Y.act a ⁻¹' {P}) : Y.genericPoint Q.val ≫ Y.genericEnd a = Y.genericPoint P := by
    refine Eq.trans ?_ (congrArg Y.genericPoint (show Y.act a Q.val = P from Q.property))
    apply pullback.hom_ext
    · rw [Category.assoc, Y.genericEnd_fst, genericPoint_fst_assoc, genericPoint_fst]; rfl
    · rw [Category.assoc, Y.genericEnd_snd, genericPoint_snd, genericPoint_snd]
  refine le_trans ?_ (hn (Y.genericPoint P))
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun Q => ⟨Y.genericPoint Q.val, h Q⟩) ?_
  exact fun Q R e => Subtype.ext (Y.genericPoint_injective (congrArg Subtype.val e))

variable [IsProper Y.π] [Algebra K ℂ]

theorem exists_act_fiber_bound (a : Id K) :
    ∃ n : ℕ, ∀ P : Y.Pt ℂ, (Y.act a ⁻¹' {P}).ncard ≤ n := by
  have := Y.isFinite_genericEnd a
  obtain ⟨n, hn⟩ := Y.exists_act_fiber_bound_of_isFinite a
  exact ⟨n, fun P => hn P⟩

/-- An automorphism fixing the image acts injectively on the entire fiber,
so the period upstairs is at most the fiber cardinality. -/
theorem change_pow_factorial_of_fix_act (a : Id K) (P : Y.Pt ℂ) (σ : Gal(ℂ/K))
    (hσ : ∀ z ∈ Y.pointField (Y.act a P), σ z = z) {n : ℕ}
    (hn : (Y.act a ⁻¹' {Y.act a P}).ncard ≤ n) : Y.change (σ ^ n.factorial).toAlgHom P = P := by
  let T := Y.act a ⁻¹' {Y.act a P}
  let : Fintype T := (Y.finite_act_fiber a _).fintype
  let x : T := ⟨P, rfl⟩
  let g (Q : T) : T := ⟨Y.change σ.toAlgHom Q.val, by
    change Y.act a (Y.change σ.toAlgHom Q.val) = Y.act a P
    rw [← Y.change_act, show Y.act a Q.val = Y.act a P from Q.property]
    exact (Y.change_eq_iff _ _).mpr hσ⟩
  have hi : Function.Injective g := fun _ _ e =>
    Subtype.ext (Y.change_injective _ (congrArg Subtype.val e))
  have hc : Fintype.card T ≤ n := by rw [← Nat.card_eq_fintype_card]; exact hn
  have hp : g^[n.factorial] x = x := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (Nat.dvd_factorial (Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts x))
      (Function.minimalPeriod_le_card.trans hc))
  have he (m : ℕ) : Y.change (σ ^ m).toAlgHom P = (g^[m] x).val := by
    induction m with
    | zero => rw [pow_zero, Y.change_one]; rfl
    | succ m ih => rw [pow_succ', Y.change_mul, ih, Function.iterate_succ_apply']
  exact (he _).trans (congrArg Subtype.val hp)

/-- A single factorial works for all automorphisms fixing the fields of the
finite-orbit images, without any bound on the degrees of the points. -/
theorem exists_finiteField_exponent (a : Id K) :
    ∃ n : ℕ, ∀ σ : Gal(ℂ/K),
      (∀ P : Y.Pt ℂ, Y.FiniteOrbit P → ∀ z ∈ Y.pointField (Y.act a P), σ z = z) →
      ∀ z ∈ Y.finiteField, (σ ^ n.factorial) z = z := by
  obtain ⟨n, hn⟩ := Y.exists_act_fiber_bound a
  refine ⟨n, fun σ hσ => ?_⟩
  change Y.finiteField ≤ FixedBy.intermediateField K ℂ (σ ^ n.factorial)
  refine (Y.fieldOf_le_iff _ _).mpr fun P _ hP => ?_
  exact (Y.change_eq_iff _ P).mp (Y.change_pow_factorial_of_fix_act a P σ (hσ P hP) (hn _))

/-- In particular, fixing the field of the finite-orbit locus on the stable
image gives bounded exponent on the field of the original model. -/
theorem exists_finiteField_exponent_over_stableImage :
    ∃ n : ℕ, ∀ σ : Gal(ℂ/K),
      (∀ z ∈ Y.fieldOf (fun P => Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ),
        σ z = z) → ∀ z ∈ Y.finiteField, (σ ^ n.factorial) z = z := by
  obtain ⟨n, hn⟩ := Y.exists_finiteField_exponent Y.stableIdeal
  refine ⟨n, fun σ hσ => hn σ fun P hP => ?_⟩
  have h := Y.finiteOrbit_enters_stableImage hP
  have hle : Y.pointField (Y.act Y.stableIdeal P) ≤
      Y.fieldOf (fun Q => Y.FiniteOrbit Q ∧ Y.geometricPoint Q ∈ Y.stableImage ℂ) :=
    (Y.fieldOf_le_iff _ _).mp le_rfl _ (Y.defined_of_finiteOrbit h.1) ⟨h.1, h.2.1⟩
  exact fun z hz => hσ z (hle hz)

#print axioms exists_point_fiber_bound
#print axioms exists_act_fiber_bound_of_isFinite
#print axioms exists_act_fiber_bound
#print axioms change_pow_factorial_of_fix_act
#print axioms exists_finiteField_exponent
#print axioms exists_finiteField_exponent_over_stableImage
end Model
end TorsionFields.Geometry
