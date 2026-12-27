import Research.Geometry.InverseEvaluationDescent

/-! Simultaneous ideal representatives for Galois actions on finite orbits.
A return acts on each coordinate of a pointed grid separately. Its cycles,
not necessarily all its points, have length dividing `(p - 1)!`. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry Filter Function IntermediateField

/-- A nonconstant cycle misses the fixed point. No injectivity of `f` is needed. -/
theorem pointed_periodic_factorial {X : Type*} [Finite X] {f : X → X} {z x : X}
    (hz : f z = z) (hx : x ∈ periodicPts f) :
    IsPeriodicPt f (Nat.card X - 1).factorial x := by
  by_cases h : IsFixedPt f x
  · exact h.isPeriodicPt _
  let c (i : Fin (minimalPeriod f x)) := f^[i.val] x
  have hi : Injective c := fun i j he => Fin.ext
    ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp he)
  have hs : ¬ Surjective c := by
    intro hs
    obtain ⟨i, hi⟩ := hs z
    apply h
    rw [← minimalPeriod_eq_one_iff_isFixedPt, ← minimalPeriod_apply_iterate hx i.val,
      show f^[i.val] x = z from hi, minimalPeriod_eq_one_iff_isFixedPt]
    exact hz
  let := Fintype.ofFinite X
  have hlt := Fintype.card_lt_of_injective_not_surjective c hi hs
  rw [Fintype.card_fin] at hlt
  rw [isPeriodicPt_iff_minimalPeriod_dvd, Nat.card_eq_fintype_card]
  exact Nat.dvd_factorial (minimalPeriod_pos_of_mem_periodicPts hx) (by omega)

namespace Model
variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (Y : Model K)

private def intoAlgebraicPart {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i : L →ₐ[K] F) : L →ₐ[K] algebraicClosure K F :=
  i.codRestrict (algebraicClosure K F).toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom i)

section Comparison
variable [IsProper Y.π]

/-- All finite-orbit points over `F` come from the same algebraic subfield of `F`. -/
theorem finiteOrbit_change_algebraicClosure {P : Y.Pt F}
    (hP : (Set.range fun a => Y.act a P).Finite) :
    ∃ Q : Y.Pt (algebraicClosure K F), Y.change (algebraicClosure K F).val Q = P := by
  obtain ⟨L, hL, Q, rfl⟩ := Disk.finiteOrbit_descends Y hP
  exact ⟨Y.change (intoAlgebraicPart L.val) Q, (Y.change_comp _ _ _).symm⟩

/-- The comparison family depends on `γ`, not on the points. Only the relative
algebraic closure of `K` in `F` needs to embed into the complex numbers. -/
theorem exists_moving_change (γ : Gal(F/K)) :
    ∃ (u : IdeleGroup K) (M : MovingIdeals u), ∀ Q : Y.Pt F,
      (Set.range fun a => Y.act a Q).Finite →
        ∀ᶠ n in atTop, Y.act (M.a n) Q = Y.change γ.toAlgHom Q := by
  let : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  let B := algebraicClosure K F
  let i : B →ₐ[K] ℂ := IsAlgClosed.lift
  let t : B →ₐ[K] B := intoAlgebraicPart (γ.toAlgHom.comp B.val)
  obtain ⟨σ, hσ⟩ := exists_complex_aut_between i (i.comp t)
  have hi : σ.toAlgHom.comp i = i.comp t := AlgHom.ext hσ
  obtain ⟨u, hu⟩ := recK_surjective (σ.restrictNormal (KAb K))
  obtain ⟨M⟩ := movingIdeals_nonempty u
  refine ⟨u, M, fun Q hQ => ?_⟩
  obtain ⟨R, rfl⟩ := Y.finiteOrbit_change_algebraicClosure hQ
  have ho : Y.FiniteOrbit (Y.change i R) :=
    (Y.finite_orbit_change i R).mpr ((Y.finite_orbit_change B.val R).mp hQ)
  filter_upwards [Y.eventually_act M σ hu.symm (Y.defined_of_finiteOrbit ho) ho] with n hn
  rw [← Y.change_act, ← Y.change_comp, hi, Y.change_comp] at hn
  rw [← Y.change_act, ← Y.change_comp, show γ.toAlgHom.comp B.val = B.val.comp t from rfl,
    Y.change_comp]
  exact congrArg (Y.change B.val) (Y.change_injective i hn)

/-- One ideal, avoiding any prescribed finite set of places, realizes the given
Galois action simultaneously on every member of the finite set `T`. -/
theorem exists_ideal_change_finite (γ : Gal(F/K)) {S : Set (Place K)} (hS : S.Finite)
    {T : Set (Y.Pt F)} (hT : T.Finite)
    (ho : ∀ Q ∈ T, (Set.range fun a => Y.act a Q).Finite) :
    ∃ a : Id K, (∀ v ∈ S, ¬ a.val ≤ v.asIdeal) ∧
      ∀ Q ∈ T, Y.act a Q = Y.change γ.toAlgHom Q := by
  obtain ⟨u, M, h⟩ := Y.exists_moving_change γ
  obtain ⟨n, hn, he⟩ := (((eventually_all_finite hS).mpr fun v _ => M.eventually_avoids v).and
    ((eventually_all_finite hT).mpr fun Q hQ => h Q (ho Q hQ))).exists
  exact ⟨M.a n, hn, he⟩

/-- Apply simultaneous comparison to the whole inverse level and its center.
In particular one can take `b = primeId v`, whether or not `v ∈ S`. -/
theorem exists_returning_ideal_change (b : Id K) {P : Y.Pt F}
    (hP : (Set.range fun a => Y.act a P).Finite) (γ : Gal(F/K))
    (hγ : Y.change γ.toAlgHom P = P) {S : Set (Place K)} (hS : S.Finite) :
    ∃ a : Id K, (∀ v ∈ S, ¬ a.val ≤ v.asIdeal) ∧ Y.act a P = P ∧
      ∀ Q : Y.Pt F, Y.act b Q = P → Y.act a Q = Y.change γ.toAlgHom Q := by
  have ht := (Y.finite_act_fiber b P).insert P
  obtain ⟨a, ha, he⟩ := Y.exists_ideal_change_finite γ hS ht (by
    rintro Q (rfl | hQ)
    · exact hP
    · exact Disk.finiteOrbit_of_act Y (a := b) (by rwa [show Y.act b Q = P from hQ]))
  exact ⟨a, ha, (he P (Set.mem_insert _ _)).trans hγ, fun Q hQ => he Q (Or.inr hQ)⟩

end Comparison

variable {a b : Id K} {P Q : Y.Pt F}

/-- A return of the center induces an endomorphism of its inverse level. -/
def actOnFiber (b : Id K) (ha : Y.act a P = P) (Q : {Q : Y.Pt F // Y.act b Q = P}) :
    {Q : Y.Pt F // Y.act b Q = P} :=
  ⟨Y.act a Q.val, by rw [Y.act_comm, Q.property, ha]⟩

lemma actOnFiber_iterate (ha : Y.act a P = P) (Q : {Q : Y.Pt F // Y.act b Q = P}) (n : ℕ) :
    ((Y.actOnFiber b ha)^[n] Q).val = Y.act (a ^ n) Q.val := by
  induction n with
  | zero => rw [pow_zero, Y.act_one]; rfl
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ, Y.act_mul]
    exact congrArg (Y.act a) ih

/-- A chart need only separate the points. Neither surjectivity onto the
product nor invertibility of any of the coordinate maps is required. -/
structure FiniteGrid (b : Id K) (P : Y.Pt F) (S : Set (Place K)) (p : ℕ) where
  ι : Type
  C : ι → Type
  finite : ∀ i, Finite (C i)
  card : ∀ i, Nat.card (C i) = p
  zero : ∀ i, C i
  coord : {Q : Y.Pt F // Y.act b Q = P} → ∀ i, C i
  injective : Injective coord
  action : ∀ a : Id K, (∀ v ∈ S, ¬ a.val ≤ v.asIdeal) → (ha : Y.act a P = P) →
    ∀ i, ∃ f : C i → C i, f (zero i) = zero i ∧
      ∀ Q, coord (Y.actOnFiber b ha Q) i = f (coord Q i)

variable {Y} {S : Set (Place K)} {p : ℕ}

/-- An ideal agreeing with a Galois element at a finite-orbit point acts
periodically there. This uses commutation with change of field. -/
lemma exists_act_pow_eq_of_change (hQ : (Set.range fun c => Y.act c Q).Finite)
    {γ : Gal(F/K)} (he : Y.act a Q = Y.change γ.toAlgHom Q) :
    ∃ n > 0, Y.act (a ^ n) Q = Q := by
  obtain ⟨i, j, hij, h⟩ := hQ.exists_lt_map_eq_of_forall_mem
    (fun n : ℕ => Set.mem_range_self (f := fun c => Y.act c Q) (a ^ n))
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  apply Y.change_injective (γ ^ i).toAlgHom
  rw [← Y.change_pow_eq_act he.symm (j - i), ← Y.change_mul, ← pow_add,
    Nat.add_sub_of_le hij.le, Y.change_pow_eq_act he.symm, Y.change_pow_eq_act he.symm]
  exact h.symm

/-- Every cycle of a returning ideal on the inverse level is killed by the
same factorial, independently of the number of coordinates. -/
theorem FiniteGrid.act_pow_factorial (G : Y.FiniteGrid b P S p)
    (hs : ∀ v ∈ S, ¬ a.val ≤ v.asIdeal) (ha : Y.act a P = P) (hQ : Y.act b Q = P)
    (hper : ∃ n > 0, Y.act (a ^ n) Q = Q) : Y.act (a ^ (p - 1).factorial) Q = Q := by
  let q : {Q : Y.Pt F // Y.act b Q = P} := ⟨Q, hQ⟩
  have hq : q ∈ periodicPts (Y.actOnFiber b ha) := by
    obtain ⟨n, hn, he⟩ := hper
    exact ⟨n, hn, Subtype.ext ((Y.actOnFiber_iterate ha q n).trans he)⟩
  suffices (Y.actOnFiber b ha)^[(p - 1).factorial] q = q from
    (Y.actOnFiber_iterate ha q _).symm.trans (congrArg Subtype.val this)
  apply G.injective
  funext i
  have := G.finite i
  obtain ⟨f, hz, hf⟩ := G.action a hs ha i
  have hm : Semiconj (fun r => G.coord r i) (Y.actOnFiber b ha) f := hf
  have hx := pointed_periodic_factorial hz (hm.mapsTo_periodicPts hq)
  rw [G.card i] at hx
  exact (hm.iterate_right _ q).trans hx

/-- In particular, if the inverse level has a pointed product chart with
`p` elements per coordinate, every Galois element fixing the center has
exponent dividing `(p - 1)!` on the entire level. -/
theorem FiniteGrid.change_pow_factorial [IsProper Y.π] (G : Y.FiniteGrid b P S p)
    (hS : S.Finite) (hP : (Set.range fun a => Y.act a P).Finite)
    (γ : Gal(F/K)) (hγ : Y.change γ.toAlgHom P = P) (hQ : Y.act b Q = P) :
    Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q := by
  obtain ⟨a, hs, ha, he⟩ := Y.exists_returning_ideal_change b hP γ hγ hS
  rw [Y.change_pow_eq_act (he Q hQ).symm]
  exact G.act_pow_factorial hs ha hQ (exists_act_pow_eq_of_change
    (Disk.finiteOrbit_of_act Y (a := b) (by rwa [hQ])) (he Q hQ))

section Transfer
variable {D E Ω : Type} [Field D] [Algebra K D] [Algebra.IsAlgebraic K D]
  [Field E] [Algebra K E] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Transport a point to a different embedding of the center's coefficient
field. All ideal return relations are preserved and reflected, even if the
ambient field `F` does not embed into `Ω`. -/
theorem exists_fiber_point_same_returns (Y : Model K) [IsProper Y.π] {P : Y.Pt D}
    (hP : (Set.range fun a => Y.act a P).Finite) (i : D →ₐ[K] Ω) (j : D →ₐ[K] F)
    {Q : Y.Pt F} (hQ : Y.act b Q = Y.change j P) :
    ∃ R : Y.Pt Ω, Y.act b R = Y.change i P ∧ ∀ a, Y.act a R = R ↔ Y.act a Q = Q := by
  let A := algebraicClosure K F
  let j' : D →ₐ[K] A := intoAlgebraicPart j
  have ho := (Y.finite_orbit_change j P).mpr hP
  obtain ⟨q, hq⟩ := Y.finiteOrbit_change_algebraicClosure
    (Disk.finiteOrbit_of_act Y (P := Q) (a := b) (by rwa [hQ]))
  have he : Y.act b q = Y.change j' P := by
    apply Y.change_injective A.val
    rw [Y.change_act, hq, ← Y.change_comp]
    exact hQ
  let : Algebra D A := j'.toRingHom.toAlgebra
  let : Algebra D Ω := i.toRingHom.toAlgebra
  have : IsScalarTower K D A := .of_algebraMap_eq' j'.comp_algebraMap.symm
  have : IsScalarTower K D Ω := .of_algebraMap_eq' i.comp_algebraMap.symm
  have : Algebra.IsAlgebraic D A := Algebra.IsAlgebraic.tower_top (K := K) D
  let t : A →ₐ[D] Ω := IsAlgClosed.lift
  have ht : (t.restrictScalars K).comp j' = i := AlgHom.ext t.commutes
  refine ⟨Y.change (t.restrictScalars K) q, ?_, fun a => ?_⟩
  · rw [← Y.change_act, he, ← Y.change_comp, ht]
  · rw [← hq, ← Y.change_act, ← Y.change_act, (Y.change_injective _).eq_iff,
      (Y.change_injective _).eq_iff]

/-- Use a grid at one place to bound Galois at another. The first field `F`
only has to contain the geometric inverse level in an algebraically closed
overfield `Ω`; the two embeddings of `D` need not induce the same place. -/
theorem FiniteGrid.change_pow_factorial_of_split [IsProper Y.π] {P : Y.Pt D}
    {i : D →ₐ[K] F} (G : Y.FiniteGrid b (Y.change i P) S p)
    (hS : S.Finite) (hP : (Set.range fun a => Y.act a P).Finite) (l : F →ₐ[K] Ω)
    (hsplit : ∀ R : Y.Pt Ω, Y.act b R = Y.change (l.comp i) P →
      ∃ U : Y.Pt F, Y.change l U = R)
    (j : D →ₐ[K] E) (γ : Gal(E/K)) (hγ : ∀ x, γ (j x) = j x)
    {Q : Y.Pt E} (hQ : Y.act b Q = Y.change j P) :
    Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q := by
  have hf : Y.change γ.toAlgHom (Y.change j P) = Y.change j P := by
    rw [← Y.change_comp, show γ.toAlgHom.comp j = j from AlgHom.ext hγ]
  have ho := (Y.finite_orbit_change j P).mpr hP
  obtain ⟨a, hs, ha, he⟩ := Y.exists_returning_ideal_change b ho γ hf hS
  have hper := exists_act_pow_eq_of_change
    (Disk.finiteOrbit_of_act Y (a := b) (by rwa [hQ])) (he Q hQ)
  obtain ⟨R, hR, hret⟩ := Y.exists_fiber_point_same_returns hP (l.comp i) j hQ
  obtain ⟨U, rfl⟩ := hsplit R hR
  have hu : Y.act b U = Y.change i P := by
    apply Y.change_injective l
    rw [Y.change_act, hR, Y.change_comp]
  have hr (c : Id K) : Y.act c U = U ↔ Y.act c Q = Q := by
    rw [← hret, ← Y.change_act, (Y.change_injective l).eq_iff]
  rw [Y.change_pow_eq_act (he Q hQ).symm, ← hr]
  apply G.act_pow_factorial hs _ hu
  · obtain ⟨n, hn, hn'⟩ := hper
    exact ⟨n, hn, (hr _).mpr hn'⟩
  · rw [← Y.change_act, (Y.change_injective i).eq_iff]
    rw [← Y.change_act, (Y.change_injective j).eq_iff] at ha
    exact ha

/-- In particular the complex grid gives the exponent over any other field
containing the coefficients of the center. -/
theorem FiniteGrid.change_pow_factorial_over [IsProper Y.π] {P : Y.Pt D}
    {i : D →ₐ[K] Ω} (G : Y.FiniteGrid b (Y.change i P) S p)
    (hS : S.Finite) (hP : (Set.range fun a => Y.act a P).Finite)
    (j : D →ₐ[K] E) (γ : Gal(E/K)) (hγ : ∀ x, γ (j x) = j x)
    {Q : Y.Pt E} (hQ : Y.act b Q = Y.change j P) :
    Y.change (γ ^ (p - 1).factorial).toAlgHom Q = Q :=
  G.change_pow_factorial_of_split hS hP (AlgHom.id K Ω) (fun R _ => ⟨R, Y.change_id R⟩)
    j γ hγ hQ

end Transfer

/-- Inside an algebraic closure of a local field (or any extension of `K`),
split the whole inverse level over a finite Galois extension. A prescribed
finite collection of further elements can be included at the same time. -/
theorem exists_galois_split_fiber (Y : Model K) [IsProper Y.π] (b : Id K) {P : Y.Pt F}
    (hP : (Set.range fun a => Y.act a P).Finite)
    {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    [IsAlgClosure F Ω] {s : Set Ω} (hs : s.Finite) :
    ∃ L : IntermediateField F Ω, FiniteDimensional F L ∧ IsGalois F L ∧ s ⊆ L ∧
      ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (IsScalarTower.toAlgHom K F Ω) P →
        ∃ R : Y.Pt L, Y.change (L.val.restrictScalars K) R = Q := by
  let i := IsScalarTower.toAlgHom K F Ω
  let T := Y.act b ⁻¹' {Y.change i P}
  have : Finite T := Y.finite_act_fiber b _
  have aux (Q : T) : ∃ x : Ω, ∀ L : IntermediateField F Ω, x ∈ L →
      ∃ R : Y.Pt L, Y.change (L.val.restrictScalars K) R = Q.val := by
    have hQ : Y.act b Q.val = Y.change i P := Q.property
    have ho := (Y.finite_orbit_change i P).mpr hP
    obtain ⟨M, hM, R, hR⟩ := Disk.finiteOrbit_descends Y
      (Disk.finiteOrbit_of_act Y (P := Q.val) (a := b) (by rwa [hQ]))
    obtain ⟨x, hx⟩ := Field.exists_primitive_element K M
    refine ⟨M.val x, fun L hL => ?_⟩
    have hin : (⊤ : IntermediateField K M) ≤ (L.restrictScalars K).comap M.val := by
      rw [← hx, adjoin_simple_le_iff]
      exact hL
    let f : M →ₐ[K] L := M.val.codRestrict (L.restrictScalars K).toSubalgebra
      (fun z => hin (show z ∈ (⊤ : IntermediateField K M) from trivial))
    exact ⟨Y.change f R, (Y.change_comp _ _ _).symm.trans hR⟩
  choose x hx using aux
  let U := adjoin F (s ∪ Set.range x)
  have : Finite (s ∪ Set.range x : Set Ω) := hs.union (Set.finite_range x)
  have : FiniteDimensional F U := finiteDimensional_adjoin fun y _ =>
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  let L := normalClosure F U Ω
  have hL : s ∪ Set.range x ⊆ L := (subset_adjoin F _).trans U.le_normalClosure
  refine ⟨L, inferInstance, IsGalois.normalClosure F U Ω, fun y hy => hL (Or.inl hy),
    fun Q hQ => ?_⟩
  exact hx ⟨Q, hQ⟩ L (hL (Or.inr (Set.mem_range_self _)))

#print axioms exists_fiber_point_same_returns
#print axioms FiniteGrid.change_pow_factorial_of_split
#print axioms FiniteGrid.change_pow_factorial_over
#print axioms exists_galois_split_fiber
#print axioms pointed_periodic_factorial
#print axioms exists_moving_change
#print axioms exists_ideal_change_finite
#print axioms exists_returning_ideal_change
#print axioms FiniteGrid.act_pow_factorial
#print axioms FiniteGrid.change_pow_factorial
end Model
end TorsionFields.Geometry
