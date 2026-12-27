import Research.Geometry.ProperPeriod
import Research.Geometry.FiniteMorphism

/-! Finite fibers on field-valued points and descent of inverse points.
The Galois orbit criterion here uses all field automorphisms of `ℂ/K`,
including those acting nontrivially on a transcendence basis. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IntermediateField

section Fiber
universe u
variable {F : Type u} [Field F] {X Z : Scheme.{u}}

private theorem finite_sections (f : X ⟶ Spec (CommRingCat.of F)) [IsFinite f] :
    Finite {P : Spec (CommRingCat.of F) ⟶ X // P ≫ f = 𝟙 _} := by
  have := isAffine_of_isAffineHom f
  let e := X.isoSpec
  let φ := Spec.preimage (e.inv ≫ f)
  let : Algebra F Γ(X, ⊤) := φ.hom.toAlgebra
  have : Module.Finite F Γ(X, ⊤) := (IsFinite.SpecMap_iff φ).mp (by
    rw [show Spec.map φ = e.inv ≫ f from Spec.map_preimage _]
    infer_instance)
  let ψ := fun P : Spec (CommRingCat.of F) ⟶ X => Spec.preimage (P ≫ e.hom)
  have h (P : Spec (CommRingCat.of F) ⟶ X) (hP : P ≫ f = 𝟙 _) : φ ≫ ψ P = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, show Spec.map φ = e.inv ≫ f from Spec.map_preimage _,
      show Spec.map (ψ P) = P ≫ e.hom from Spec.map_preimage _, Category.assoc,
      e.hom_inv_id_assoc, hP]
  refine Finite.of_injective (β := Γ(X, ⊤) →ₐ[F] F) (fun P =>
    ⟨(ψ P.val).hom, fun c => ConcreteCategory.congr_hom (h P.val P.property) c⟩) ?_
  intro P Q he
  have : ψ P.val = ψ Q.val := CommRingCat.hom_ext (congrArg AlgHom.toRingHom he)
  apply Subtype.ext
  apply (cancel_mono e.hom).mp
  exact (Spec.map_preimage _).symm.trans ((congrArg Spec.map this).trans (Spec.map_preimage _))

/-- The fiber of a finite morphism on `F`-valued points is finite. Neither
algebraic closedness of `F` nor reducedness of the fiber is required. -/
theorem finite_point_fiber (f : X ⟶ Z) [IsFinite f] (P : Spec (CommRingCat.of F) ⟶ Z) :
    Finite {Q : Spec (CommRingCat.of F) ⟶ X // Q ≫ f = P} := by
  have := finite_sections (pullback.snd f P)
  let lift (Q : {Q : Spec (CommRingCat.of F) ⟶ X // Q ≫ f = P}) :=
    pullback.lift Q.val (𝟙 _) (Q.property.trans (Category.id_comp P).symm)
  refine Finite.of_injective (fun Q => (⟨lift Q, pullback.lift_snd _ _ _⟩ :
    {R : Spec (CommRingCat.of F) ⟶ pullback f P // R ≫ pullback.snd f P = 𝟙 _})) ?_
  intro Q R h
  have e : lift Q = lift R := congrArg Subtype.val h
  apply Subtype.ext
  simpa only [lift, pullback.lift_fst] using congrArg (· ≫ pullback.fst f P) e

end Fiber

variable {K : Type} [Field K]

/-- A transcendental number admits every integral translate as a conjugate:
translate the variables of a transcendence basis containing it. -/
private lemma translate_transcendental [Algebra K ℂ] {z : ℂ} (hz : Transcendental K z) (n : ℕ) :
    ∃ σ : Gal(ℂ/K), σ z = z + n := by
  have hs : AlgebraicIndepOn K id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (x := fun i : ({z} : Set ℂ) => (i : ℂ)) ⟨z,rfl⟩).mpr hz
  obtain ⟨B,hB,hv⟩ := exists_isTranscendenceBasis_superset hs
  let v : B → ℂ := Subtype.val
  let i : B := ⟨z,hB rfl⟩
  let e : MvPolynomial B K ≃ₐ[K] MvPolynomial B K := AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j => (MvPolynomial.X j : MvPolynomial B K) + n)
    (MvPolynomial.aeval fun j => (MvPolynomial.X j : MvPolynomial B K) - n)
    (by apply MvPolynomial.algHom_ext; intro j; simp)
    (by apply MvPolynomial.algHom_ext; intro j; simp)
  let f := hv.1.aevalEquiv
  let g := (f.symm.trans e).trans f
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let t := IsAlgClosure.equivOfEquiv ℂ ℂ g.toRingEquiv
  have ht (x : K) : t (algebraMap K ℂ x) = algebraMap K ℂ x := by
    rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range v)) ℂ x]
    exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g.toRingEquiv _).trans
      (congrArg (algebraMap (Algebra.adjoin K (Set.range v)) ℂ) (g.commutes x))
  refine ⟨{ t with commutes' := ht }, ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g.toRingEquiv (f (MvPolynomial.X i))
  change t (f (MvPolynomial.X i) : ℂ) = (f (e (f.symm (f (MvPolynomial.X i)))) : ℂ) at h
  rw [f.symm_apply_apply] at h
  change t z = z + n
  simpa [f,e,i] using h

namespace Model
variable [NumberField K] (Y : Model K)

section Generic
variable {F : Type} [Field F] [Algebra K F]

/-- The map of schemes to the generic fiber attached to a model point. -/
def genericPoint (P : Y.Pt F) : Spec (CommRingCat.of F) ⟶ Y.genericFiber :=
  pullback.lift P.val (Spec.map (CommRingCat.ofHom (algebraMap K F))) (by
    rw [P.property, genericMap, genericMap, ← Spec.map_comp]
    rfl)

@[reassoc (attr := simp)] lemma genericPoint_fst (P : Y.Pt F) :
    Y.genericPoint P ≫ pullback.fst Y.π (genericMap K K) = P.val := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma genericPoint_snd (P : Y.Pt F) :
    Y.genericPoint P ≫ pullback.snd Y.π (genericMap K K) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := pullback.lift_snd _ _ _

lemma genericPoint_injective : Function.Injective (Y.genericPoint (F := F)) := by
  intro P Q h
  apply Subtype.ext
  simpa only [genericPoint_fst] using congrArg (· ≫ pullback.fst Y.π (genericMap K K)) h

/-- A finite lift to the generic fiber suffices, even if the integral
endomorphism is not finite. -/
theorem finite_act_fiber_of_lift (a : Id K) (f : Y.genericFiber ⟶ Y.genericFiber) [IsFinite f]
    (h₁ : f ≫ pullback.fst Y.π (genericMap K K) = pullback.fst Y.π (genericMap K K) ≫ Y.ψ a)
    (h₂ : f ≫ pullback.snd Y.π (genericMap K K) = pullback.snd Y.π (genericMap K K))
    (P : Y.Pt F) : (Y.act a ⁻¹' {P}).Finite := by
  have := finite_point_fiber f (Y.genericPoint P)
  have h (Q : Y.act a ⁻¹' {P}) : Y.genericPoint Q.val ≫ f = Y.genericPoint P := by
    refine Eq.trans ?_ (congrArg Y.genericPoint (show Y.act a Q.val = P from Q.property))
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, genericPoint_fst_assoc, genericPoint_fst]; rfl
    · rw [Category.assoc, h₂, genericPoint_snd, genericPoint_snd]
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun Q => (⟨Y.genericPoint Q.val, h Q⟩ :
    {R : Spec (CommRingCat.of F) ⟶ Y.genericFiber // R ≫ f = Y.genericPoint P})) ?_
  exact fun Q R e => Subtype.ext (Y.genericPoint_injective (congrArg Subtype.val e))

end Generic

variable [Algebra K ℂ]

/-- Finite Galois orbit characterizes definition over a number field, even
when the starting point is an arbitrary complex point. -/
theorem defined_iff_finite_conjugates (P : Y.Pt ℂ) :
    Y.Defined P ↔ (Set.range fun σ : Gal(ℂ/K) => Y.change σ.toAlgHom P).Finite := by
  constructor
  · rintro ⟨L,hL,Q,rfl⟩
    refine (Set.finite_range fun i : L →ₐ[K] ℂ => Y.change i Q).subset ?_
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ.toAlgHom.comp L.val, Y.change_comp _ _ _⟩
  intro h
  let S := Set.range fun σ : Gal(ℂ/K) => Y.change σ.toAlgHom P
  have : Finite S := h
  let c (σ : Gal(ℂ/K)) : S := ⟨Y.change σ.toAlgHom P, σ, rfl⟩
  have hc {σ τ : Gal(ℂ/K)} (e : c σ = c τ) (z : Y.pointField P) : σ z = τ z :=
    (Y.change_eq_change_iff _ _ P).mp (congrArg Subtype.val e) z z.property
  have : Algebra.IsAlgebraic K (Y.pointField P) := by
    refine ⟨fun z => (isAlgebraic_algHom_iff _ (Y.pointField P).val.injective).mp ?_⟩
    by_contra ht
    choose σ hσ using translate_transcendental (K := K) (z := z) ht
    apply Infinite.not_finite (α := ℕ)
    refine Finite.of_injective (fun n => c (σ n)) fun m n e => ?_
    exact Nat.cast_injective (R := ℂ) (add_left_cancel ((hσ m).symm.trans ((hc e z).trans (hσ n))))
  choose σ hσ using fun i : Y.pointField P →ₐ[K] ℂ =>
    exists_complex_aut_between (Y.pointField P).val i
  have : Finite (Y.pointField P →ₐ[K] ℂ) := by
    refine Finite.of_injective (fun i => c (σ i)) fun i j e => AlgHom.ext fun z => ?_
    exact (hσ i z).symm.trans ((hc e z).trans (hσ j z))
  have : Nonempty (Y.pointField P →ₐ[K] ℂ) := ⟨(Y.pointField P).val⟩
  apply (Y.defined_iff P).mpr
  apply Module.finite_of_finrank_pos
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable,
    Field.finSepDegree_eq_of_isAlgClosed K (Y.pointField P) ℂ]
  exact Nat.card_pos

variable {a : Id K} {P : Y.Pt ℂ}

/-- Conjugation commutes with the ideal action, so the conjugates upstairs
lie in finitely many finite fibers. -/
theorem defined_of_act_of_finite_fibers (hf : ∀ Q : Y.Pt ℂ, (Y.act a ⁻¹' {Q}).Finite)
    (hd : Y.Defined (Y.act a P)) : Y.Defined P := by
  apply (Y.defined_iff_finite_conjugates P).mpr
  have h := (Y.defined_iff_finite_conjugates _).mp hd
  refine (h.preimage' (f := Y.act a) (fun Q _ => hf Q)).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ,Y.change_act _ _ _⟩

/-- The same argument applies to the joint orbit under all ideals. -/
theorem finiteOrbit_of_act_of_finite_fibers (hf : ∀ Q : Y.Pt ℂ, (Y.act a ⁻¹' {Q}).Finite)
    (ho : Y.FiniteOrbit (Y.act a P)) : Y.FiniteOrbit P := by
  unfold FiniteOrbit at *
  refine (ho.preimage' (f := Y.act a) (fun Q _ => hf Q)).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨b,Y.act_comm _ _ _⟩

end Model
end TorsionFields.Geometry

#print axioms TorsionFields.Geometry.finite_point_fiber
#print axioms TorsionFields.Geometry.Model.finite_act_fiber_of_lift
#print axioms TorsionFields.Geometry.Model.defined_iff_finite_conjugates
#print axioms TorsionFields.Geometry.Model.defined_of_act_of_finite_fibers
#print axioms TorsionFields.Geometry.Model.finiteOrbit_of_act_of_finite_fibers

namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

variable {K : Type} [Field K] [NumberField K]

/-- A closed fiber of a separated finite-type scheme all of whose residue fields are finite
consists of finitely many closed points. -/
theorem finite_special_fiber {X : Scheme.{0}} (f : X ⟶ Base K) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (v : Place K) (h : ∀ x : X, f x = ⟨v.asIdeal, inferInstance⟩ → Finite (X.residueField x)) :
    (f ⁻¹' {⟨v.asIdeal, inferInstance⟩}).Finite := by
  have : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have hc : IsClosed (f ⁻¹' {⟨v.asIdeal, inferInstance⟩}) :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr v.isMaximal).preimage f.continuous
  obtain ⟨S,hS,hcS,hiS,e⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [e]
  refine hS.sUnion fun T hT => ?_
  let x := (hiS T hT).genericPoint
  have hx : IsGenericPoint x T := (hiS T hT).isGenericPoint_genericPoint (hcS T hT)
  have hm : x ∈ f ⁻¹' {⟨v.asIdeal, inferInstance⟩} := e.symm ▸ Set.mem_sUnion.mpr ⟨T,hT,hx.mem⟩
  have := h x hm
  have : IsFinite (X.fromSpecResidueField x ≫ f) := by
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
    rw [← hφ, IsFinite.SpecMap_iff]
    let := φ.hom.toAlgebra
    exact Module.Finite.of_finite
  have : IsProper (X.fromSpecResidueField x) := .of_comp _ f
  have hclosed : IsClosed ({x} : Set X) := by
    rw [← Scheme.range_fromSpecResidueField]
    exact (X.fromSpecResidueField x).isClosedMap.isClosed_range
  rw [← hx.def, hclosed.closure_eq]
  exact Set.finite_singleton _

namespace Model
variable (Y : Model K)

/-- At a residue-field point fixed by a positive iterate, Frobenius to
that power is the identity on the residue field itself. -/
lemma finite_residue_of_fixed (v : Place K) {n : ℕ} (hn : 0 < n)
    {L : Type} [Field L] (i : 𝓞 K →+* L) (hi : v.asIdeal ≤ RingHom.ker i)
    (P : Spec (CommRingCat.of L) ⟶ Y.X) [Mono P]
    (hP : P ≫ Y.π = Spec.map (CommRingCat.ofHom i))
    (hfix : P ≫ Y.ψ (primeId v ^ n) = P) : Finite L := by
  obtain ⟨F,hF⟩ := ReturnComparison.exists_frobenius v i hi
  have hφ := Y.frobenius v L i hi F hF P hP
  have iter (m : ℕ) : ∃ G : L →+* L, (∀ x, G x = x ^ (norm v ^ m)) ∧
      P ≫ Y.ψ (primeId v ^ m) = Spec.map (CommRingCat.ofHom G) ≫ P := by
    induction m with
    | zero =>
      refine ⟨RingHom.id _, fun x => by simp, ?_⟩
      change P ≫ Y.ψ (primeId v ^ 0) = Spec.map (𝟙 _) ≫ P
      rw [pow_zero, Y.one, Spec.map_id, Category.id_comp, Category.comp_id]
    | succ m ih =>
      obtain ⟨G,hG,hg⟩ := ih
      refine ⟨G.comp F, fun x => ?_, ?_⟩
      · rw [RingHom.comp_apply, hG, hF, ← pow_mul, pow_succ']
      · rw [pow_succ, Y.mul, ← Category.assoc, hg, Category.assoc, hφ, ← Spec.map_comp_assoc]
        rfl
  obtain ⟨G,hG,hg⟩ := iter n
  have he : CommRingCat.ofHom G = 𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono P).mp
    rw [← hg, hfix, Spec.map_id, Category.id_comp]
  have hq : 1 < norm v := by
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  refine Finite.of_not_infinite fun _ =>
    FiniteField.X_pow_card_sub_X_ne_zero L (one_lt_pow₀ hq hn.ne') (Polynomial.funext fun x => ?_)
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
    ← hG, sub_eq_zero]
  exact ConcreteCategory.congr_hom he x

variable [IsProper Y.π]

/-- The fixed subscheme of a positive prime iterate has finite generic
fiber. No dominance, reducedness or smoothness hypothesis is needed. -/
theorem isFinite_fixed_generic (v : Place K) {n : ℕ} (hn : 0 < n) :
    IsFinite (pullback.snd (equalizer.ι (Y.ψ (primeId v ^ n)) (𝟙 _) ≫ Y.π) (genericMap K K)) := by
  have : Y.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from Y.π]
    infer_instance
  let a := primeId v ^ n
  let Z := equalizer (Y.ψ a) (𝟙 _)
  let j : Z ⟶ Y.X := equalizer.ι (Y.ψ a) (𝟙 _)
  refine isFinite_pullback_snd_genericMap (j ≫ Y.π) v (finite_special_fiber _ v ?_)
  intro x hx
  let P := Z.fromSpecResidueField x ≫ j
  obtain ⟨i,hi⟩ := Spec.map_surjective (P ≫ Y.π)
  let p : Spec (Z.residueField x) := ⟨⊥, inferInstance⟩
  have he : Spec.map i p = ⟨v.asIdeal, inferInstance⟩ := by
    rw [hi, show P = _ from rfl, Category.assoc, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply, hx]
  refine Y.finite_residue_of_fixed v hn i.hom (congrArg PrimeSpectrum.asIdeal he).ge P hi.symm ?_
  have hj : j ≫ Y.ψ a = j := (equalizer.condition _ _).trans (Category.comp_id _)
  change (Z.fromSpecResidueField x ≫ j) ≫ Y.ψ a = _
  rw [Category.assoc, hj]

/-- There are only finitely many points of any prescribed positive return
time, over an arbitrary extension field. -/
theorem finite_return_points {F : Type} [Field F] [Algebra K F] (v : Place K) {n : ℕ} (hn : 0 < n) :
    {P : Y.Pt F | Y.act (primeId v ^ n) P = P}.Finite := by
  let a := primeId v ^ n
  let Z := equalizer (Y.ψ a) (𝟙 _)
  let j : Z ⟶ Y.X := equalizer.ι (Y.ψ a) (𝟙 _)
  let f := j ≫ Y.π
  let i := Spec.map (CommRingCat.ofHom (algebraMap K F))
  have : IsFinite (pullback.snd f (genericMap K K)) := Y.isFinite_fixed_generic v hn
  have := finite_point_fiber (pullback.snd f (genericMap K K)) i
  let S := {P : Y.Pt F | Y.act a P = P}
  let lift (P : S) : Spec (CommRingCat.of F) ⟶ Z := equalizer.lift P.val.val
    ((congrArg Subtype.val (show Y.act a P.val = P.val from P.property)).trans
      (Category.comp_id _).symm)
  have hl (P : S) : lift P ≫ j = P.val.val := equalizer.lift_ι _ _
  have hf (P : S) : lift P ≫ f = i ≫ genericMap K K := by
    rw [show f = j ≫ Y.π from rfl, ← Category.assoc, hl, P.val.property]
    unfold i genericMap
    rw [← Spec.map_comp]
    rfl
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun P : S => (⟨pullback.lift (lift P) i (hf P), pullback.lift_snd _ _ _⟩ :
    {R : Spec (CommRingCat.of F) ⟶ pullback f (genericMap K K) // R ≫ pullback.snd f (genericMap K K) = i})) ?_
  intro P Q e
  apply Subtype.ext
  apply Subtype.ext
  have h := congrArg (fun R => R ≫ pullback.fst f (genericMap K K) ≫ j) (congrArg Subtype.val e)
  simpa only [pullback.lift_fst_assoc, hl] using h

omit [IsProper Y.π] in
theorem finite_act_fiber_of_isFinite {F : Type} [Field F] [Algebra K F] (a : Id K)
    [IsFinite (Y.genericEnd a)] (P : Y.Pt F) : (Y.act a ⁻¹' {P}).Finite :=
  Y.finite_act_fiber_of_lift a _ (Y.genericEnd_fst a) (Y.genericEnd_snd a) P

theorem finite_act_fiber {F : Type} [Field F] [Algebra K F] (a : Id K) (P : Y.Pt F) :
    (Y.act a ⁻¹' {P}).Finite := by
  have := Y.isFinite_genericEnd a
  exact Y.finite_act_fiber_of_isFinite a P

variable [Algebra K ℂ] {P : Y.Pt ℂ} {a : Id K}

theorem defined_act_iff (a : Id K) (P : Y.Pt ℂ) : Y.Defined (Y.act a P) ↔ Y.Defined P :=
  ⟨Y.defined_of_act_of_finite_fibers (Y.finite_act_fiber a), fun h => Y.defined_act h a⟩

theorem finiteOrbit_act_iff (a : Id K) (P : Y.Pt ℂ) : Y.FiniteOrbit (Y.act a P) ↔ Y.FiniteOrbit P :=
  ⟨Y.finiteOrbit_of_act_of_finite_fibers (Y.finite_act_fiber a), fun h => Y.finiteOrbit_act h a⟩

theorem defined_of_returns {v : Place K} (h : Y.Returns P v) : Y.Defined P := by
  obtain ⟨n,hn,he⟩ := h
  apply (Y.defined_iff_finite_conjugates P).mpr
  refine (Y.finite_return_points v hn).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact (Y.change_act σ.toAlgHom _ P).symm.trans (congrArg (Y.change σ.toAlgHom) he)

/-- Even starting with arbitrary complex points, a finite joint orbit is
automatically defined over a number field on a proper model. -/
theorem defined_of_finiteOrbit (h : Y.FiniteOrbit P) : Y.Defined P := by
  obtain ⟨p,hp,hprime⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let v : Place K := ⟨p,hprime,hp⟩
  obtain ⟨n,hn⟩ := Y.finiteOrbit_tail h v
  exact (Y.defined_act_iff _ _).mp (Y.defined_of_returns hn)

theorem defined_of_periodic (h : Y.Periodic P) : Y.Defined P :=
  Y.defined_of_finiteOrbit (Y.periodic_finiteOrbit h)

/-- Inverse points in the last paragraph of the inverse-density argument.
Neither the starting point nor its chosen inverse needs a field of
definition in the hypotheses. -/
theorem inverse_periodic (h : Y.Periodic (Y.act a P)) : Y.Defined P ∧ Y.Periodic P := by
  have ho := (Y.finiteOrbit_act_iff a P).mp (Y.periodic_finiteOrbit h)
  have hd := Y.defined_of_finiteOrbit ho
  exact ⟨hd,Y.finiteOrbit_periodic hd ho⟩

end Model
end TorsionFields.Geometry

#print axioms TorsionFields.Geometry.Model.isFinite_fixed_generic
#print axioms TorsionFields.Geometry.Model.finite_return_points
#print axioms TorsionFields.Geometry.Model.finite_act_fiber
#print axioms TorsionFields.Geometry.Model.defined_act_iff
#print axioms TorsionFields.Geometry.Model.finiteOrbit_act_iff
#print axioms TorsionFields.Geometry.Model.defined_of_finiteOrbit
#print axioms TorsionFields.Geometry.Model.inverse_periodic
