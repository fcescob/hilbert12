import Research.Geometry.MovingAction

/-! Finite joint orbits over arbitrary extension fields. Only the image of the
coordinate algebra of a finite generic scheme needs to embed into `ℂ`. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The image algebra of a point of a finite `K`-scheme is a finite extension of `K`. -/
private lemma descend_finite_point {T : Scheme.{0}} (π : T ⟶ Spec (CommRingCat.of K))
    [IsFinite π] (R : Spec (CommRingCat.of F) ⟶ T)
    (hR : R ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F))) :
    ∃ L : IntermediateField K F, FiniteDimensional K L ∧
      ∃ Q : Spec (CommRingCat.of L) ⟶ T, Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ Q = R := by
  have := isAffine_of_isAffineHom π
  let e := T.isoSpec
  let φ := Spec.preimage (e.inv ≫ π)
  let ψ := Spec.preimage (R ≫ e.hom)
  let : Algebra K Γ(T, ⊤) := φ.hom.toAlgebra
  have : Module.Finite K Γ(T, ⊤) := (IsFinite.SpecMap_iff φ).mp (by
    rw [show Spec.map φ = e.inv ≫ π from Spec.map_preimage _]
    infer_instance)
  have he : φ ≫ ψ = CommRingCat.ofHom (algebraMap K F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map φ = e.inv ≫ π from Spec.map_preimage _,
      show Spec.map ψ = R ≫ e.hom from Spec.map_preimage _, Category.assoc,
      e.hom_inv_id_assoc, hR]
  let a : Γ(T, ⊤) →ₐ[K] F := ⟨ψ.hom, fun c => ConcreteCategory.congr_hom he c⟩
  have hfin : Module.Finite K a.range :=
    Module.Finite.of_surjective a.rangeRestrict.toLinearMap a.rangeRestrict_surjective
  let L := Algebra.IsAlgebraic.toIntermediateField a.range
  let j := ψ.hom.codRestrict L fun x => ⟨x, rfl⟩
  refine ⟨L, hfin, Spec.map (CommRingCat.ofHom j) ≫ e.inv, ?_⟩
  rw [← Spec.map_comp_assoc]
  change Spec.map ψ ≫ e.inv = R
  rw [show Spec.map ψ = R ≫ e.hom from Spec.map_preimage _, Category.assoc,
    e.hom_inv_id, Category.comp_id]

variable [NumberField K] (Y : Model K) [IsProper Y.π] {P : Y.Pt F}

private def FactorsFinite (P : Y.Pt F) : Prop :=
  ∃ (T : Scheme.{0}) (π : T ⟶ Spec (CommRingCat.of K)), IsFinite π ∧
    ∃ (m : T ⟶ Y.genericFiber) (R : Spec (CommRingCat.of F) ⟶ T),
      R ≫ m = Y.genericPoint P ∧ R ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F))

private lemma factors_of_returns {v : Place K} (h : Y.Returns P v) : FactorsFinite Y P := by
  obtain ⟨n, hn, hfix⟩ := h
  let j := equalizer.ι (Y.ψ (primeId v ^ n)) (𝟙 _)
  let f := j ≫ Y.π
  let i := Spec.map (CommRingCat.ofHom (algebraMap K F))
  let Q := equalizer.lift P.val ((congrArg Subtype.val hfix).trans (Category.comp_id _).symm)
  have hj : Q ≫ j = P.val := equalizer.lift_ι _ _
  have hf : Q ≫ f = i ≫ genericMap K K := by
    rw [show f = j ≫ Y.π from rfl, ← Category.assoc, hj, P.property]
    unfold i genericMap
    rw [← Spec.map_comp]
    rfl
  let m := pullback.lift (pullback.fst f (genericMap K K) ≫ j)
    (pullback.snd f (genericMap K K)) (by rw [Category.assoc]; exact pullback.condition)
  refine ⟨_, pullback.snd f (genericMap K K), Y.isFinite_fixed_generic v hn,
    m, pullback.lift Q i hf, ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, show m ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      pullback.lift_fst_assoc, hj, Y.genericPoint_fst]
  · rw [Category.assoc, show m ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      pullback.lift_snd, Y.genericPoint_snd]

private lemma factors_of_act (a : Id K) (h : FactorsFinite Y (Y.act a P)) : FactorsFinite Y P := by
  obtain ⟨T, π, hπ, m, R, hm, hR⟩ := h
  have := Y.isFinite_genericEnd a
  have he : Y.genericPoint P ≫ Y.genericEnd a = R ≫ m := by
    rw [hm]
    apply pullback.hom_ext
    · rw [Category.assoc, Y.genericEnd_fst, Y.genericPoint_fst_assoc, Y.genericPoint_fst]
      rfl
    · rw [Category.assoc, Y.genericEnd_snd, Y.genericPoint_snd, Y.genericPoint_snd]
  refine ⟨_, pullback.snd (Y.genericEnd a) m ≫ π, inferInstance,
    pullback.fst (Y.genericEnd a) m, pullback.lift _ _ he, pullback.lift_fst _ _ _, ?_⟩
  rw [pullback.lift_snd_assoc, hR]

/-- A finite orbit over any field extension of `K` descends to a number field.
Take a periodic tail for one prime and pull its finite fixed locus back along the
initial iterate. This works even if the ambient field is too large to embed in `ℂ`. -/
theorem finiteOrbit_descends (h : (Set.range fun a => Y.act a P).Finite) :
    ∃ L : IntermediateField K F, FiniteDimensional K L ∧ ∃ Q : Y.Pt L, Y.change L.val Q = P := by
  obtain ⟨p, hp, hprime⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let v : Place K := ⟨p, hprime, hp⟩
  obtain ⟨i, j, hlt, he⟩ := h.exists_lt_map_eq_of_forall_mem
    (fun n : ℕ => Set.mem_range_self (f := fun a => Y.act a P) (primeId v ^ n))
  have ht : Y.Returns (Y.act (primeId v ^ i) P) v := by
    refine ⟨j-i, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Y.act_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact he.symm
  obtain ⟨T, π, hπ, m, R, hm, hR⟩ := factors_of_act Y _ (factors_of_returns Y ht)
  obtain ⟨L, hL, Q, hQ⟩ := descend_finite_point π R hR
  let t := Spec.map (CommRingCat.ofHom L.val.toRingHom)
  let q := Q ≫ m ≫ pullback.fst Y.π (genericMap K K)
  have hq : t ≫ q = P.val := by
    unfold q t
    rw [← Category.assoc, hQ, ← Category.assoc, hm, Y.genericPoint_fst]
  have := Flat.epi_of_flat_of_surjective t
  refine ⟨L, hL, ⟨q, (cancel_epi t).mp ?_⟩, Subtype.ext hq⟩
  rw [← Category.assoc, hq, P.property]
  unfold t genericMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => (L.val.commutes _).symm))

/-- Inverse images of a finite joint orbit have finite joint orbit, over the given
field and without choosing an algebraic closure. -/
theorem finiteOrbit_of_act {a : Id K} (h : (Set.range fun b => Y.act b (Y.act a P)).Finite) :
    (Set.range fun b => Y.act b P).Finite := by
  refine (h.preimage' (f := Y.act a) (fun Q _ => Y.finite_act_fiber a Q)).subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨b, Y.act_comm _ _ _⟩

variable [Algebra K ℂ] {u : IdeleGroup K}

/-- The moving-ideal comparison on points over any extension of `K`. -/
theorem eventually_act_of_finiteOrbit (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (h : (Set.range fun a => Y.act a P).Finite) : ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  obtain ⟨L, hL, Q, rfl⟩ := finiteOrbit_descends Y h
  let i : L →ₐ[K] ℂ := IsAlgClosed.lift
  have ho : Y.FiniteOrbit (Y.change i Q) :=
    (Y.finite_orbit_change i Q).mpr ((Y.finite_orbit_change L.val Q).mp h)
  refine ((Y.fixes_iff_eventually_act M).mp hfix _ (Y.defined_of_finiteOrbit ho) ho).mono
    fun n hn => ?_
  rw [← Y.change_act] at hn ⊢
  exact congrArg (Y.change L.val) (Y.change_injective i hn)

#print axioms finiteOrbit_descends
#print axioms finiteOrbit_of_act
#print axioms eventually_act_of_finiteOrbit
end TorsionFields.Geometry.Disk
