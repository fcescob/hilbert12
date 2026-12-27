import Research.Geometry.FiniteGridGalois
import Research.Geometry.LubinRoots

/-! Simultaneous splitting of Lubin polynomials and a geometric inverse level.
Only the relative algebraic part of the splitting field is used to compare
this level with a fiber over another embedding of the center. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IntermediateField LubinCoordinates

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  (Y : Model K) [IsProper Y.π] {P : Y.Pt D}

/-- The extension is taken inside a fixed algebraic closure of the local field.
The two `K`-algebras in the conclusion are chosen for the given `ι`; no
`K`-algebra structure on the local field is required from the caller. -/
theorem exists_galois_split_lubin_fiber {p : ℕ} [Fact p.Prime] {J : Type} [Finite J]
    (hP : (Set.range fun c => Y.act c P).Finite) (ι : D →+* ℚ_[p]) (b : Id K) (a : J → ℤ_[p]) :
    ∃ F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] F ∧ IsGalois ℚ_[p] F ∧
      (∀ j, ((firstPoly (a j)).map (algebraMap ℚ_[p] F)).Splits) ∧
      (∀ j, ((secondPoly (a j)).map (algebraMap ℚ_[p] F)).Splits) ∧
      ∃ (_ : Algebra K F) (i : D →ₐ[K] F), i.toRingHom = (algebraMap ℚ_[p] F).comp ι ∧
        ∃ (_ : Algebra K (AlgebraicClosure ℚ_[p])) (l : F →ₐ[K] AlgebraicClosure ℚ_[p]),
          l.toRingHom = F.val.toRingHom ∧
          ∀ Q : Y.Pt (AlgebraicClosure ℚ_[p]), Y.act b Q = Y.change (l.comp i) P →
            ∃ R : Y.Pt F, Y.change l R = Q := by
  let Ω := AlgebraicClosure ℚ_[p]
  let : Algebra K ℚ_[p] := (ι.comp (algebraMap K D)).toAlgebra
  let j : D →ₐ[K] ℚ_[p] := ⟨ι, fun _ => rfl⟩
  let s := ⋃ k, (firstPoly (a k)).rootSet Ω ∪ (secondPoly (a k)).rootSet Ω
  have hs : s.Finite := Set.finite_iUnion fun k =>
    ((firstPoly (a k)).rootSet_finite Ω).union ((secondPoly (a k)).rootSet_finite Ω)
  obtain ⟨F, hF, hg, hr, hsplit⟩ := Y.exists_galois_split_fiber b
    ((Y.finite_orbit_change j P).mpr hP) hs
  let i := (IsScalarTower.toAlgHom K ℚ_[p] F).comp j
  let l := F.val.restrictScalars K
  refine ⟨F, hF, hg, fun k => ?_, fun k => ?_, inferInstance, i, rfl,
    inferInstance, l, rfl, fun Q hQ => hsplit Q ?_⟩
  · exact splits_of_splits (IsAlgClosed.splits _) fun x hx =>
      hr (Set.mem_iUnion.mpr ⟨k, Or.inl hx⟩)
  · exact splits_of_splits (IsAlgClosed.splits _) fun x hx =>
      hr (Set.mem_iUnion.mpr ⟨k, Or.inr hx⟩)
  · rw [← Y.change_comp]
    exact hQ

section Transfer
variable {F Ω E : Type} [Field F] [Algebra K F] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field E] [Algebra K E]

/-- A finite-orbit point descends along any embedding of an algebraically closed
field over `K`, since the image contains every element algebraic over `K`. -/
private theorem finiteOrbit_change_of_algClosed (t : Ω →ₐ[K] E) {Q : Y.Pt E}
    (hQ : (Set.range fun c => Y.act c Q).Finite) :
    ∃ q : Y.Pt Ω, Y.change t q = Q := by
  obtain ⟨R, hR⟩ := Y.finiteOrbit_change_algebraicClosure hQ
  let : Algebra Ω E := t.toRingHom.toAlgebra
  have : IsScalarTower K Ω E := .of_algebraMap_eq' t.comp_algebraMap.symm
  let v := (algebraicClosure K E).val.codRestrict t.range fun x =>
    (mem_algebraicClosure_iff'.mp x.property).mem_range_algebraMap_of_minpoly_splits
      (K := Ω) (IsAlgClosed.splits _)
  let e := AlgEquiv.ofInjectiveField t
  let u := e.symm.toAlgHom.comp v
  have he : t.comp u = (algebraicClosure K E).val :=
    AlgHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (v x))
  exact ⟨Y.change u R, by rw [← Y.change_comp, he, hR]⟩

variable [Algebra.IsAlgebraic K D] [IsAlgClosed E] {b : Id K}

/-- A single embedding of the algebraic part of `F` over the chosen embedding
of `D` represents the *entire* geometric inverse level in `E`. -/
theorem exists_algebraic_fiber_lift_of_split (hP : (Set.range fun c => Y.act c P).Finite)
    (i : D →ₐ[K] F) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (l.comp i) P →
      ∃ R : Y.Pt F, Y.change l R = Q) (j : D →ₐ[K] E) :
    ∃ (i' : D →ₐ[K] algebraicClosure K F) (t : algebraicClosure K F →ₐ[K] E),
      (algebraicClosure K F).val.comp i' = i ∧ t.comp i' = j ∧
      ∀ Q : Y.Pt E, Y.act b Q = Y.change j P →
        ∃ R : Y.Pt (algebraicClosure K F), Y.change t R = Q := by
  let A := algebraicClosure K F
  let B := algebraicClosure K Ω
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed K
  let i' : D →ₐ[K] A := i.codRestrict A.toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom i)
  let k : A →ₐ[K] B := (l.comp A.val).codRestrict B.toSubalgebra fun x =>
    (map_mem_algebraicClosure_iff l).mpr x.property
  let d := k.comp i'
  let : Algebra D B := d.toRingHom.toAlgebra
  let : Algebra D E := j.toRingHom.toAlgebra
  have : IsScalarTower K D B := .of_algebraMap_eq' d.comp_algebraMap.symm
  have : IsScalarTower K D E := .of_algebraMap_eq' j.comp_algebraMap.symm
  have : Algebra.IsAlgebraic D B := Algebra.IsAlgebraic.tower_top (K := K) D
  let f : B →ₐ[D] E := IsAlgClosed.lift
  let t := f.restrictScalars K
  have ht : t.comp d = j := AlgHom.ext f.commutes
  refine ⟨i', t.comp k, rfl, ht, fun Q hQ => ?_⟩
  have ho := (Y.finite_orbit_change j P).mpr hP
  obtain ⟨q, rfl⟩ := Y.finiteOrbit_change_of_algClosed t
    (Disk.finiteOrbit_of_act Y (P := Q) (a := b) (by rwa [hQ]))
  have hq : Y.act b q = Y.change d P := by
    apply Y.change_injective t
    rw [Y.change_act, hQ, ← Y.change_comp, ht]
  have hb : Y.act b (Y.change B.val q) = Y.change (l.comp i) P := by
    rw [← Y.change_act, hq, ← Y.change_comp]
    rfl
  obtain ⟨R, hR⟩ := hsplit _ hb
  have ho' := (Y.finite_orbit_change (l.comp i) P).mpr hP
  obtain ⟨r, rfl⟩ := Y.finiteOrbit_change_algebraicClosure ((Y.finite_orbit_change l R).mp
    (Disk.finiteOrbit_of_act Y (a := b) (by rwa [hR, hb])))
  refine ⟨r, ?_⟩
  rw [Y.change_comp]
  apply congrArg (Y.change t)
  apply Y.change_injective B.val
  rw [← Y.change_comp, show B.val.comp k = l.comp A.val from rfl, Y.change_comp, hR]

private def changeFiberEquiv {U : Y.Pt F} {V : Y.Pt E} (t : F →ₐ[K] E)
    (ht : Y.change t U = V) (hs : ∀ Q : Y.Pt E, Y.act b Q = V →
      ∃ R : Y.Pt F, Y.change t R = Q) :
    {R : Y.Pt F // Y.act b R = U} ≃ {Q : Y.Pt E // Y.act b Q = V} :=
  Equiv.ofBijective (fun R => ⟨Y.change t R.val, by rw [← Y.change_act, R.property, ht]⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (Y.change_injective t (congrArg Subtype.val h))
    · rintro ⟨Q, hQ⟩
      obtain ⟨R, rfl⟩ := hs Q hQ
      exact ⟨⟨R, Y.change_injective t (by rw [Y.change_act, hQ, ht])⟩, rfl⟩)

/-- Transport the inverse fiber bijectively, preserving every further operator
condition with the same target. In particular `E` may be `ℂ`. -/
theorem exists_equiv_act_fiber_of_split (hP : (Set.range fun c => Y.act c P).Finite)
    (i : D →ₐ[K] F) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (l.comp i) P →
      ∃ R : Y.Pt F, Y.change l R = Q) (j : D →ₐ[K] E) :
    ∃ e : {R : Y.Pt F // Y.act b R = Y.change i P} ≃ {Q : Y.Pt E // Y.act b Q = Y.change j P},
      ∀ R d, Y.act d R.val = Y.change i P ↔ Y.act d (e R).val = Y.change j P := by
  obtain ⟨i', t, hi, ht, hs⟩ := Y.exists_algebraic_fiber_lift_of_split hP i l hsplit j
  let A := algebraicClosure K F
  have ho := (Y.finite_orbit_change i P).mpr hP
  let e := Y.changeFiberEquiv (b := b) A.val
    (show Y.change A.val (Y.change i' P) = Y.change i P by rw [← Y.change_comp, hi])
    (fun R hR => Y.finiteOrbit_change_algebraicClosure
      (Disk.finiteOrbit_of_act Y (a := b) (by rwa [hR])))
  let g := Y.changeFiberEquiv t
    (show Y.change t (Y.change i' P) = Y.change j P by rw [← Y.change_comp, ht]) hs
  refine ⟨e.symm.trans g, fun R d => ?_⟩
  obtain ⟨r, rfl⟩ := e.surjective R
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  change Y.act d (Y.change A.val r.val) = _ ↔ Y.act d (Y.change t r.val) = _
  rw [← Y.change_act, ← Y.change_act, ← hi, ← ht, Y.change_comp, Y.change_comp,
    (Y.change_injective A.val).eq_iff, (Y.change_injective t).eq_iff]

/-- For an actual overfield of `F`, every point is obtained by the prescribed
base change, not just by some comparison of the algebraic parts. -/
theorem split_act_fiber_over (hP : (Set.range fun c => Y.act c P).Finite)
    (i : D →ₐ[K] F) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (l.comp i) P →
      ∃ R : Y.Pt F, Y.change l R = Q) (m : F →ₐ[K] E) :
    ∀ Q : Y.Pt E, Y.act b Q = Y.change (m.comp i) P → ∃ R : Y.Pt F, Y.change m R = Q := by
  obtain ⟨e, _⟩ := Y.exists_equiv_act_fiber_of_split hP i l hsplit (m.comp i)
  let A := {R : Y.Pt F // Y.act b R = Y.change i P}
  have : Finite A := Y.finite_act_fiber b _
  let f : A → A := fun R => e.symm ⟨Y.change m R.val, by
    rw [← Y.change_act, R.property, Y.change_comp]⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Y.change_injective m (congrArg Subtype.val (e.symm.injective h)))
  intro Q hQ
  obtain ⟨R, hR⟩ := Finite.surjective_of_injective hf (e.symm ⟨Q, hQ⟩)
  exact ⟨R.val, congrArg Subtype.val (e.symm.injective hR)⟩

/-- Numerical comparison for an arbitrary (possibly infinite or empty) set of
additional inverse-image conditions. -/
theorem card_act_fiber_inter_of_split (hP : (Set.range fun c => Y.act c P).Finite)
    (i : D →ₐ[K] F) (l : F →ₐ[K] Ω)
    (hsplit : ∀ Q : Y.Pt Ω, Y.act b Q = Y.change (l.comp i) P →
      ∃ R : Y.Pt F, Y.change l R = Q) (j : D →ₐ[K] E) (S : Set (Id K)) :
    Nat.card {R : Y.Pt F // Y.act b R = Y.change i P ∧ ∀ d ∈ S, Y.act d R = Y.change i P} =
    Nat.card {Q : Y.Pt E // Y.act b Q = Y.change j P ∧ ∀ d ∈ S, Y.act d Q = Y.change j P} := by
  obtain ⟨e, he⟩ := Y.exists_equiv_act_fiber_of_split hP i l hsplit j
  let u (R : Y.Pt F) := ∀ d ∈ S, Y.act d R = Y.change i P
  let v (Q : Y.Pt E) := ∀ d ∈ S, Y.act d Q = Y.change j P
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ u).symm.trans
    ((e.subtypeEquiv ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ v))
  exact fun R => forall_congr' fun d => forall_congr' fun _ => he R d

end Transfer

#print axioms exists_galois_split_lubin_fiber
#print axioms exists_algebraic_fiber_lift_of_split
#print axioms exists_equiv_act_fiber_of_split
#print axioms split_act_fiber_over
#print axioms card_act_fiber_inter_of_split
end TorsionFields.Geometry.Model
