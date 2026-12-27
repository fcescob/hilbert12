import Research.Geometry.SplitChart
import Research.Geometry.LubinRoots

/-! Simultaneous Lubin coordinates for the centered scheme points of a split chart. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison Disk LubinCoordinates
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] (C : Y.SplitChart P ι v J)
  {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]

/-- The actual first preimage of the extended section inside the residue disk. -/
abbrev FirstLevel (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R] :=
  {Q : CenteredPoint C.π C.y R // Q.val ≫ C.lift = sp (algebraMap ℤ_[p] R) ≫ C.z}

/-- A return preserves the first level, even when it is not invertible on it. -/
def firstPostcomp (a : Y.returnSubmonoid P) (Q : C.FirstLevel R) : C.FirstLevel R := by
  refine ⟨Q.val.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a), ?_⟩
  change (Q.val.val ≫ Y.baseEnd C.g a.val) ≫ C.lift = _
  have he : Y.baseEnd C.g a.val ≫ C.lift = C.lift ≫ Y.baseEnd C.g a.val := by
    rw [lift, ← Y.baseEnd_mul, mul_comm, Y.baseEnd_mul]
  rw [Category.assoc, he, ← Category.assoc, Q.property, Category.assoc, C.section_fixed a]

namespace Diagonal
variable {C} [DecidableEq J] (B : C.Diagonal)
  [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap ℤ_[p] R)]

/-- The same change of formal coordinates is used for every coefficient ring. -/
def coordEquiv (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap ℤ_[p] R)] :
    CenteredPoint C.π C.y R ≃ (J → maximalIdeal R) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  exact (C.chart.pointEquiv R).trans (B.isLift.diskEquiv R)

theorem coordEquiv_baseChange {S : Type} [CommRing S] [IsLocalRing S] [Algebra ℤ_[p] S]
    [IsAdicComplete (maximalIdeal S) S] [IsLocalHom (algebraMap ℤ_[p] S)]
    (Q : CenteredPoint C.π C.y R) (f : R →ₐ[ℤ_[p]] S) [IsLocalHom f] :
    B.coordEquiv S (Q.baseChange f) = mapDiskPoint f (B.coordEquiv R Q) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  rw [coordEquiv, Equiv.trans_apply, C.chart.pointEquiv_baseChange,
    ← B.isLift.mapDiskPoint_diskEquiv]
  rfl

theorem coordEquiv_aut (Q : CenteredPoint C.π C.y R) (σ : R ≃ₐ[ℤ_[p]] R) :
    B.coordEquiv R (Q.baseChange σ.toAlgHom) = mapDiskPoint σ (B.coordEquiv R Q) :=
  B.coordEquiv_baseChange Q σ.toAlgHom

@[simp] theorem coordEquiv_ofSection :
    B.coordEquiv R (CenteredPoint.ofSection R C.section_eq rfl) = 0 := by
  have h : B.coordEquiv ℤ_[p] (CenteredPoint.ofSection ℤ_[p] C.section_eq rfl) = 0 := by
    rw [coordEquiv, Equiv.trans_apply, C.origin, B.isLift.diskEquiv_zero]
  let f := Algebra.ofId ℤ_[p] R
  have : IsLocalHom f := ⟨fun x hx => isUnit_of_map_unit (algebraMap ℤ_[p] R) x hx⟩
  have he : CenteredPoint.ofSection R C.section_eq rfl =
      (CenteredPoint.ofSection ℤ_[p] C.section_eq rfl).baseChange f := by
    apply Subtype.ext
    change sp (algebraMap ℤ_[p] R) ≫ C.z = sp f.toRingHom ≫ sp (algebraMap ℤ_[p] ℤ_[p]) ≫ C.z
    rw [← Category.assoc, ← sp_comp, Algebra.algebraMap_self, RingHom.comp_id]
    rfl
  rw [he, B.coordEquiv_baseChange, h]
  exact funext fun _ => Subtype.ext (map_zero f)

theorem coordEquiv_eq_zero_iff (Q : CenteredPoint C.π C.y R) :
    B.coordEquiv R Q = 0 ↔ Q.val = sp (algebraMap ℤ_[p] R) ≫ C.z := by
  rw [← B.coordEquiv_ofSection (R := R), (B.coordEquiv R).injective.eq_iff]
  exact Subtype.val_inj.symm

/-- Every scheme return acts by its diagonal scalars in these coordinates. -/
theorem coordEquiv_postcomp (a : Y.returnSubmonoid P) (Q : CenteredPoint C.π C.y R) (j : J) :
    B.coordEquiv R (Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)) j =
      evalScalar (B.isUnit j) (B.value a j) (B.coordEquiv R Q j) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have he : C.chart.pointEquiv R (Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)) =
      evalMap (C.series a) (C.constant a) (C.chart.pointEquiv R Q) :=
    funext fun i => Subtype.ext (C.chart.pointEquiv_postcomp Q _ _ i)
  rw [coordEquiv, Equiv.trans_apply, he]
  exact B.isLift.diskEquiv_commuting (C.constant a) (B.jac a) (C.commute C.prime a) _ j

theorem coordEquiv_lift (Q : CenteredPoint C.π C.y R) (j : J) :
    B.coordEquiv R (Q.postcomp (Y.baseEnd_snd C.g (primeId v)) (C.closed_fixed C.prime)) j =
      evalAct (B.unit j) (B.coordEquiv R Q j) := by
  rw [B.coordEquiv_postcomp C.prime, B.slope, evalScalar_uniformizer]

theorem postcomp_eq_section_iff (a : Y.returnSubmonoid P) (Q : CenteredPoint C.π C.y R) :
    Q.val ≫ Y.baseEnd C.g a.val = sp (algebraMap ℤ_[p] R) ≫ C.z ↔
      ∀ j, evalScalar (B.isUnit j) (B.value a j) (B.coordEquiv R Q j) = 0 := by
  refine (B.coordEquiv_eq_zero_iff
    (Q.postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a))).symm.trans ?_
  rw [funext_iff]
  exact forall_congr' fun j => by rw [B.coordEquiv_postcomp, Pi.zero_apply]

theorem firstLevel_iff (Q : CenteredPoint C.π C.y R) :
    Q.val ≫ C.lift = sp (algebraMap ℤ_[p] R) ≫ C.z ↔
      ∀ j, phi (B.unit j) (B.coordEquiv R Q j).val = 0 := by
  rw [B.postcomp_eq_section_iff C.prime]
  exact forall_congr' fun j => by rw [B.slope, evalScalar_uniformizer, Subtype.ext_iff]; rfl

/-- The pointed set in one factor of the first inverse level. -/
abbrev FirstRoot (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R] (j : J) :=
  {x : maximalIdeal R // phi (B.unit j) x.val = 0}

def firstZero (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R] (j : J) :
    B.FirstRoot R j :=
  ⟨0, congrArg Subtype.val (evalAct_zero (R := R) (B.unit j))⟩

/-- A bijection, not just a parametrization of the field-valued roots. -/
def firstEquiv (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalHom (algebraMap ℤ_[p] R)] :
    C.FirstLevel R ≃ (∀ j, B.FirstRoot R j) :=
  ((B.coordEquiv R).subtypeEquiv (q := fun t => ∀ j, phi (B.unit j) (t j).val = 0)
    B.firstLevel_iff).trans (Equiv.subtypePiEquivPi
      (p := fun j (x : maximalIdeal R) => phi (B.unit j) x.val = 0))

theorem firstEquiv_apply (Q : C.FirstLevel R) (j : J) :
    (B.firstEquiv R Q j).val = B.coordEquiv R Q.val j := rfl

omit [IsLocalHom (algebraMap ℤ_[p] R)] in
/-- The scalar acts within the root set since it commutes with the defining lift. -/
def firstAction (a : Y.returnSubmonoid P) (j : J) (x : B.FirstRoot R j) : B.FirstRoot R j := by
  refine ⟨evalScalar (B.isUnit j) (B.value a j) x.val, ?_⟩
  have hx : evalAct (B.unit j) x.val = 0 := Subtype.ext x.property
  have he : evalAct (B.unit j) (evalScalar (B.isUnit j) (B.value a j) x.val) = 0 := by
    rw [← evalScalar_commute (B.isUnit j) (B.value a j) x.val, hx, evalScalar_zero_point]
  exact congrArg Subtype.val he

omit [IsLocalHom (algebraMap ℤ_[p] R)] in
@[simp] theorem firstAction_zero (a : Y.returnSubmonoid P) (j : J) :
    B.firstAction a j (B.firstZero R j) = B.firstZero R j :=
  Subtype.ext (evalScalar_zero_point (B.isUnit j) (B.value a j))

theorem firstEquiv_postcomp (a : Y.returnSubmonoid P) (Q : C.FirstLevel R) (j : J) :
    B.firstEquiv R (C.firstPostcomp a Q) j = B.firstAction a j (B.firstEquiv R Q j) :=
  Subtype.ext (B.coordEquiv_postcomp a Q.val j)

/-- A coordinate can vary freely precisely when every chosen return kills that factor. -/
theorem firstLevel_killed_iff (A : Set (Y.returnSubmonoid P)) (Q : C.FirstLevel R) :
    (∀ a ∈ A, Q.val.val ≫ Y.baseEnd C.g a.val = sp (algebraMap ℤ_[p] R) ≫ C.z) ↔
      ∀ j, (B.firstEquiv R Q j).val = 0 ∨ ∀ a ∈ A, (p : ℤ_[p]) ∣ B.value a j := by
  have he (j : J) (a : Y.returnSubmonoid P) := evalScalar_first_eq_zero_iff (B.isUnit j)
    (x := B.coordEquiv R Q.val j) (Subtype.ext (B.firstEquiv R Q j).property) (B.value a j)
  constructor
  · intro h j
    refine or_iff_not_imp_left.mpr fun hn a ha => ?_
    exact ((he j a).mp ((B.postcomp_eq_section_iff a Q.val).mp (h a ha) j)).resolve_left hn
  · intro h a ha
    apply (B.postcomp_eq_section_iff a Q.val).mpr
    exact fun j => (he j a).mpr ((h j).imp_right fun hj => hj a ha)

section Count
variable (R) {F : Type} [Field F] [Algebra R F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
  [IsScalarTower ℤ_[p] R F] [IsScalarTower ℤ_[p] ℚ_[p] F] [IsFractionRing R F]
  [IsIntegrallyClosed R] [CharP (ResidueField R) p]

/-- Count a simultaneous inverse fiber for an arbitrary (possibly infinite) set of returns. -/
theorem card_firstLevel_killed
    (hs : ∀ j, ((firstPoly (B.unit j)).map (algebraMap ℚ_[p] F)).Splits)
    (A : Set (Y.returnSubmonoid P)) :
    Nat.card {Q : C.FirstLevel R //
      ∀ a ∈ A, Q.val.val ≫ Y.baseEnd C.g a.val = sp (algebraMap ℤ_[p] R) ≫ C.z} =
        p ^ (Finset.univ.filter fun j => ∀ a ∈ A, (p : ℤ_[p]) ∣ B.value a j).card := by
  let d (j : J) := ∀ a ∈ A, (p : ℤ_[p]) ∣ B.value a j
  let t (j : J) (x : B.FirstRoot R j) := x.val = 0 ∨ d j
  let e := ((B.firstEquiv R).subtypeEquiv (q := fun f => ∀ j, t j (f j))
    (B.firstLevel_killed_iff A)).trans (Equiv.subtypePiEquivPi (p := t))
  have hc (j : J) : Nat.card (Subtype (t j)) = if d j then p else 1 := by
    split_ifs with h
    · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := t j) (fun _ => Or.inr h))]
      exact natCard_firstRoots R (B.isUnit j) (hs j)
    · have hz (x : Subtype (t j)) : x.val.val = 0 := x.property.resolve_right h
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun x y => Subtype.ext (Subtype.ext ((hz x).trans (hz y).symm))⟩,
          ⟨⟨B.firstZero R j, Or.inl rfl⟩⟩⟩
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_congr rfl (fun j _ => hc j),
    ← Finset.prod_filter, Finset.prod_const]
end Count

/-- The point parametrized along a single Lubin axis, with all other coordinates zero. -/
def axisPoint (j : J) (x : maximalIdeal R) : CenteredPoint C.π C.y R :=
  (B.coordEquiv R).symm (Pi.single j x)

@[simp] theorem coordEquiv_axisPoint (j : J) (x : maximalIdeal R) :
    B.coordEquiv R (B.axisPoint j x) = Pi.single j x :=
  (B.coordEquiv R).apply_symm_apply _

theorem axisPoint_injective (j : J) : Function.Injective (B.axisPoint (R := R) j) :=
  (B.coordEquiv R).symm.injective.comp (Pi.single_injective j)

theorem axisPoint_eq_section_iff (j : J) (x : maximalIdeal R) :
    (B.axisPoint j x).val = sp (algebraMap ℤ_[p] R) ≫ C.z ↔ x = 0 := by
  rw [← B.coordEquiv_eq_zero_iff, B.coordEquiv_axisPoint]
  exact ⟨fun h => by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h j,
    fun h => by rw [h, Pi.single_zero]⟩

theorem axisPoint_aut (σ : R ≃ₐ[ℤ_[p]] R) (j : J) {x y : maximalIdeal R}
    (h : σ x.val = y.val) :
    sp σ.toAlgHom.toRingHom ≫ (B.axisPoint j x).val = (B.axisPoint j y).val := by
  change ((B.axisPoint j x).baseChange σ.toAlgHom).val = _
  apply congrArg Subtype.val
  apply (B.coordEquiv R).injective
  rw [B.coordEquiv_aut, B.coordEquiv_axisPoint, B.coordEquiv_axisPoint]
  funext k
  apply Subtype.ext
  change σ ((Pi.single j x : J → maximalIdeal R) k).val =
    ((Pi.single j y : J → maximalIdeal R) k).val
  by_cases hk : k = j
  · subst k
    simpa only [Pi.single_eq_same] using h
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    exact map_zero σ

theorem axisPoint_postcomp (a : Y.returnSubmonoid P) (j : J) (x : maximalIdeal R) :
    (B.axisPoint j x).val ≫ Y.baseEnd C.g a.val =
      (B.axisPoint j (evalScalar (B.isUnit j) (B.value a j) x)).val := by
  change ((B.axisPoint j x).postcomp (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)).val = _
  apply congrArg Subtype.val
  apply (B.coordEquiv R).injective
  funext k
  rw [B.coordEquiv_postcomp, B.coordEquiv_axisPoint, B.coordEquiv_axisPoint]
  by_cases hk : k = j
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, evalScalar_zero_point]

theorem axisPoint_lift (j : J) (x : maximalIdeal R) :
    (B.axisPoint j x).val ≫ C.lift = (B.axisPoint j (evalAct (B.unit j) x)).val := by
  simpa only [B.slope, evalScalar_uniformizer] using B.axisPoint_postcomp C.prime j x

theorem axisPoint_lift_sq (j : J) {x : maximalIdeal R} (hx : (phi (B.unit j))^[2] x.val = 0) :
    (B.axisPoint j x).val ≫ Y.baseEnd C.g (primeId v ^ 2) = sp (algebraMap ℤ_[p] R) ≫ C.z := by
  rw [sq, Y.baseEnd_mul, ← Category.assoc, B.axisPoint_lift, B.axisPoint_lift,
    B.axisPoint_eq_section_iff]
  exact Subtype.ext hx

/-- Every return divisible by `p²` in the chosen coordinate sends its second level
to the section, regardless of the other diagonal entries. -/
theorem axisPoint_second_eq_section (a : Y.returnSubmonoid P) (j : J) {x : maximalIdeal R}
    (hx : (phi (B.unit j))^[2] x.val = 0) (ha : (p : ℤ_[p]) ^ 2 ∣ B.value a j) :
    (B.axisPoint j x).val ≫ Y.baseEnd C.g a.val = sp (algebraMap ℤ_[p] R) ≫ C.z := by
  rw [B.axisPoint_postcomp, B.axisPoint_eq_section_iff]
  exact evalScalar_second_eq_zero (B.isUnit j) (Subtype.ext hx) ha

#print axioms axisPoint_aut
#print axioms axisPoint_lift_sq
#print axioms axisPoint_second_eq_section

#print axioms coordEquiv
#print axioms coordEquiv_ofSection
#print axioms coordEquiv_aut
#print axioms coordEquiv_postcomp
#print axioms firstEquiv
#print axioms firstAction_zero
#print axioms firstEquiv_postcomp
#print axioms card_firstLevel_killed
end Diagonal
end TorsionFields.Geometry.Model.SplitChart
