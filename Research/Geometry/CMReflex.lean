import Research.Geometry.OrbitFamilies

/-! The reflex field of a row and the type on it. The normal closure is only
used to make the fixed field finite; the row need not be on a CM field. -/
noncomputable section
namespace TorsionFields.Geometry.CMReflex
open IntermediateField NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] (B : Row K)

local instance normal : Normal ℚ (normalClosure ℚ K ℂ) := by
  have hn : IsNormalClosure ℚ K (normalClosure ℚ K ℂ) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  exact hn.normal

/-- The stabilizer, viewed in the finite Galois group. -/
def stabilizer : Subgroup Gal((normalClosure ℚ K ℂ)/ℚ) :=
  (MulAction.stabilizer Aut B).map (AlgEquiv.restrictNormalHom (normalClosure ℚ K ℂ))

/-- The reflex field with its distinguished inclusion in the complex numbers. -/
def field : IntermediateField ℚ ℂ := lift (fixedField (stabilizer B))

theorem field_le : field B ≤ normalClosure ℚ K ℂ := lift_le _

instance numberField : NumberField (field B) := by
  have : FiniteDimensional ℚ (field B) := FiniteDimensional.of_injective
    (inclusion (field_le B)).toLinearMap (inclusion_injective (field_le B))
  exact NumberField.of_module_finite ℚ _

private theorem smul_eq_of_restrict {g h : Aut}
    (he : g.restrictNormal (normalClosure ℚ K ℂ) = h.restrictNormal (normalClosure ℚ K ℂ)) :
    g • B = h • B := by
  have he' (i : Emb K) : g • i = h • i := by
    obtain ⟨j,rfl⟩ := (normalClosure.algHomEquiv ℚ K ℂ).surjective i
    refine AlgHom.ext fun x => ?_
    exact (AlgEquiv.restrictNormal_apply _ g (j x)).symm.trans
      ((congrArg Subtype.val (DFunLike.congr_fun he (j x))).trans
        (AlgEquiv.restrictNormal_apply _ h (j x)))
  exact congrArg (fun f : Emb K → Emb K => f '' B) (funext he')

/-- Fixing the distinguished copy of the reflex field and preserving the row
are equivalent, even for complex automorphisms before restriction. -/
theorem fixingSubgroup_field : (field B).fixingSubgroup = MulAction.stabilizer Aut B := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have hr : g.restrictNormal (normalClosure ℚ K ℂ) ∈ stabilizer B := by
      rw [← fixingSubgroup_fixedField (stabilizer B), IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact Subtype.ext ((AlgEquiv.restrictNormal_apply _ g x).trans
        (hg x ((mem_lift x).mpr hx)))
    obtain ⟨h,hh,he⟩ := hr
    exact (smul_eq_of_restrict B (g := g) (h := h) he.symm).trans
      (MulAction.mem_stabilizer_iff.mp hh)
  · intro hg
    rintro _ ⟨x,hx,rfl⟩
    have he := (mem_fixedField_iff (stabilizer B) x).mp hx (g.restrictNormal _)
      ⟨g,MulAction.mem_stabilizer_iff.mpr hg,rfl⟩
    exact (AlgEquiv.restrictNormal_apply _ g x).symm.trans (congrArg Subtype.val he)

theorem smul_val_eq_iff (g h : Aut) :
    g • (field B).val = h • (field B).val ↔ g • B = h • B := by
  have hs (a : Aut) : a • (field B).val = (field B).val ↔ a • B = B := by
    rw [← MulAction.mem_stabilizer_iff (g := a) (a := B), ← fixingSubgroup_field,
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun he x hx => DFunLike.congr_fun he ⟨x,hx⟩, fun he => AlgHom.ext fun x => he _ x.property⟩
  simpa only [mul_smul, inv_smul_eq_iff] using hs (h⁻¹ * g)

private def extend (i : Emb (field B)) : Aut :=
  (MulAction.exists_smul_eq Aut (field B).val i).choose

private theorem extend_spec (i : Emb (field B)) : extend B i • (field B).val = i :=
  (MulAction.exists_smul_eq Aut (field B).val i).choose_spec

/-- The embeddings of the reflex field are indexed by *distinct* translates. -/
def embEquiv : Emb (field B) ≃ MulAction.orbit Aut B :=
  Equiv.ofBijective (fun i => ⟨extend B i • B, extend B i, rfl⟩) (by
    constructor
    · intro i j h
      have he := (smul_val_eq_iff B (extend B i) (extend B j)).mpr (congrArg Subtype.val h)
      rwa [extend_spec, extend_spec] at he
    · rintro ⟨_, g, rfl⟩
      exact ⟨g • (field B).val, Subtype.ext ((smul_val_eq_iff B _ g).mp (extend_spec B _))⟩)

theorem embEquiv_smul_val (g : Aut) : (embEquiv B (g • (field B).val)).val = g • B :=
  (smul_val_eq_iff B _ g).mp (extend_spec B _)

@[simp] theorem embEquiv_val : (embEquiv B (field B).val).val = B :=
  by simpa only [one_smul] using embEquiv_smul_val B 1

theorem embEquiv_smul (g : Aut) (i : Emb (field B)) :
    (embEquiv B (g • i)).val = g • (embEquiv B i).val := by
  obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq Aut (field B).val i
  rw [← mul_smul, embEquiv_smul_val, embEquiv_smul_val, mul_smul]

theorem finrank_field : Module.finrank ℚ (field B) = (MulAction.orbit Aut B).ncard := by
  rw [← AlgHom.card ℚ (field B) ℂ, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (embEquiv B)

variable {B}

/-- Conjugation acts by complementation on the *whole orbit*. -/
theorem embEquiv_cc (hB : HalfRow B) (i : Emb (field B)) :
    (embEquiv B (cc • i)).val = (embEquiv B i).valᶜ := by
  rw [embEquiv_smul]
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_eq_of_mul_eq_one_right cc_mul]
  exact (hB.orbit_subset (embEquiv B i).property).isHalf τ

theorem isCMField (hB : HalfRow B) : IsCMField (field B) := by
  apply isCMField_of_cc_commute
  · intro g i
    apply (embEquiv B).injective
    apply Subtype.ext
    rw [embEquiv_cc hB, embEquiv_smul, embEquiv_smul, embEquiv_cc hB, Set.smul_set_compl]
  · intro i hi
    have he := embEquiv_cc hB i
    rw [hi] at he
    exact iff_not_self (Set.ext_iff.mp he (IsAlgClosed.lift : Emb K))

variable (B) [Algebra K ℂ]

/-- The inverse type: a translate belongs to it when it contains the
chosen embedding of `K`. -/
def typeRow : Row (field B) := {i | IsScalarTower.toAlgHom ℚ K ℂ ∈ (embEquiv B i).val}

theorem mem_typeRow_iff (g : Aut) :
    g • (field B).val ∈ typeRow B ↔ g⁻¹ • IsScalarTower.toAlgHom ℚ K ℂ ∈ B := by
  change IsScalarTower.toAlgHom ℚ K ℂ ∈ (embEquiv B _).val ↔ _
  rw [embEquiv_smul_val, Set.mem_smul_set_iff_inv_smul_mem]

theorem typeRow_isHalf (hB : HalfRow B) : IsHalf (cc • ·) (typeRow B) := by
  intro i
  change IsScalarTower.toAlgHom ℚ K ℂ ∈ (embEquiv B (cc • i)).val ↔ _
  rw [embEquiv_cc hB]
  rfl

theorem typeRow_halfRow (hB : HalfRow B) : HalfRow (typeRow B) := by
  let := isCMField hB
  exact (halfRow_iff_isHalf _).mpr (typeRow_isHalf B hB)

/-- Right multiplication by an automorphism over `K` preserves membership of
an inverse restriction. No CM or normality assumption on `K` enters here. -/
theorem stabilizes_typeRow (g : Gal(ℂ/K)) :
    g.restrictScalars ℚ ∈ MulAction.stabilizer Aut (typeRow B) := by
  have hg : g.restrictScalars ℚ • IsScalarTower.toAlgHom ℚ K ℂ =
      IsScalarTower.toAlgHom ℚ K ℂ := AlgHom.ext fun x => g.commutes x
  rw [MulAction.mem_stabilizer_iff]
  ext i
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [typeRow, Set.mem_ofPred_eq, embEquiv_smul, Set.mem_inv_smul_set_iff, hg]

/-- In fact the reflex field of the inverse type already lies in the maximal
CM subfield of `K`, embedded in `ℂ` by the chosen structure map. -/
theorem double_field_le_evenField (hB : HalfRow B) :
    field (typeRow B) ≤ (evenField K).map (IsScalarTower.toAlgHom ℚ K ℂ) := by
  intro z hz
  have ha := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : field (typeRow B))).algHom
    (field (typeRow B)).val
  apply (mem_iff_fixed_complex _ ha).mpr
  intro g hg
  suffices hs : g ∈ MulAction.stabilizer Aut (typeRow B) by
    rw [← fixingSubgroup_field, IntermediateField.mem_fixingSubgroup_iff] at hs
    exact hs z hz
  have he : restrictEmb (evenField K) (g • IsScalarTower.toAlgHom ℚ K ℂ) =
      restrictEmb (evenField K) (IsScalarTower.toAlgHom ℚ K ℂ) :=
    AlgHom.ext fun x => hg _ ⟨x,x.property,rfl⟩
  rw [MulAction.mem_stabilizer_iff]
  ext i
  obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq Aut (field B).val i
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul, mem_typeRow_iff, mem_typeRow_iff,
    mul_inv_rev, inv_inv, mul_smul]
  obtain ⟨Φ,_,hΦ⟩ := hB.descends
  rw [hΦ, Set.mem_preimage, Set.mem_preimage, restrictEmb_smul, he, restrictEmb_smul]

#print axioms fixingSubgroup_field
#print axioms embEquiv_smul
#print axioms finrank_field
#print axioms isCMField
#print axioms mem_typeRow_iff
#print axioms typeRow_halfRow
#print axioms stabilizes_typeRow
#print axioms double_field_le_evenField
end TorsionFields.Geometry.CMReflex
