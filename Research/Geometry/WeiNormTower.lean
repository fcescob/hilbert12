import Research.Geometry.WeiBase

/-! Norm–restriction on the actual maximal abelian subfields of `ℂ`.
The comparison takes place in finite simple layers over the two bases. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open IntermediateField GlobalClassFieldTheory.Reciprocity
open scoped Classical IsMulCommutative

section Fields
variable (F K : Type) [Field F] [Field K] [Algebra F K] [Algebra F ℂ] [Algebra K ℂ]
  [IsScalarTower F K ℂ]

/-- Commutation on a complex algebraic number over the smaller base
implies commutation over the larger one. -/
theorem KAb_le_restrictScalars : KAb F ≤ (KAb K).restrictScalars F := by
  intro z hz
  have ha := (abelian_algebraic (mem_KAb.mp hz)).tower_top K
  obtain ⟨_,_⟩ := finite_abelian_of_complex_commute ha (fun σ τ =>
    commute_of_mem_abelian (KAb F) hz (σ.restrictScalars F) (τ.restrictScalars F))
  exact abelian_le_KAb K⟮z⟯ (mem_adjoin_simple_self K z)

/-- The inclusion covering the specified tower `F → K → ℂ`. -/
def KAbInclusion : KAb F →ₐ[F] KAb K := inclusion (KAb_le_restrictScalars F K)

variable {F}

theorem adjoin_le_KAb {E : IntermediateField F ℂ} (hE : E ≤ KAb F) :
    adjoin K (E : Set ℂ) ≤ KAb K :=
  adjoin_le_iff.mpr fun _ hz => KAb_le_restrictScalars F K (hE hz)

theorem realAbelian_le_KAb : realAbelian K ≤ KAb K :=
  adjoin_le_KAb K (le_refl (KAb (Plus K)))

end Fields

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K ℂ]

private lemma artin_layer {L : IntermediateField K ℂ} [NumberField L] [IsAbelianGalois K L]
    (hL : L ≤ KAb K) (t : IdeleGroup K) (z : L) :
    (infiniteGlobalArtinMonoidHom K (KAb K) t (inclusion hL z) : ℂ) =
      (globalArtinMonoidHom (L := L) t z : ℂ) := by
  let : Algebra L (KAb K) := (inclusion hL).toRingHom.toAlgebra
  let : IsScalarTower K L (KAb K) := IsScalarTower.of_algHom (inclusion hL)
  have he := restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K L (KAb K) t
  rw [← he]
  exact congrArg (KAb K).val
    ((infiniteGlobalArtinMonoidHom K (KAb K) t).restrictNormal_commutes L z).symm

private lemma recK_eq_artin_inv (t : IdeleGroup K) :
    recK K t = infiniteGlobalArtinMonoidHom K (KAb K) t⁻¹ := by
  rw [map_inv]
  rfl

section Tower
variable [Algebra F K] [Algebra F ℂ] [IsScalarTower F K ℂ]

private lemma artin_norm_layer {L : IntermediateField F ℂ} {M : IntermediateField K ℂ}
    [NumberField L] [NumberField M] [IsAbelianGalois F L] [IsAbelianGalois K M]
    (h : L ≤ M.restrictScalars F) (t : IdeleGroup K) (z : L) :
    (globalArtinMonoidHom (L := M) t (inclusion h z) : ℂ) =
      (globalArtinMonoidHom (L := L) (IdeleGroup.norm F K t) z : ℂ) := by
  let i : L →ₐ[F] M := inclusion h
  let : Algebra L M := i.toRingHom.toAlgebra
  let : IsScalarTower F L M := IsScalarTower.of_algHom i
  have he := DFunLike.congr_fun
    (globalArtinMonoidHom_norm_restriction (K := F) (L := L) (K' := K) (L' := M)) t
  simp only [MonoidHom.comp_apply] at he
  rw [← he]
  exact congrArg M.val (AlgEquiv.restrictNormal_commutes
    (AlgEquiv.restrictScalars F (globalArtinMonoidHom (L := M) t)) L z).symm

/-- Reciprocity commutes with the inclusion of the entire abelian extension
of `F`, evaluated element by element. Both `recK`s use inverse Artin. -/
theorem recK_norm_apply (t : IdeleGroup K) (x : KAb F) :
    (recK K t (KAbInclusion F K x) : ℂ) =
      (recK F (IdeleGroup.norm F K t) x : ℂ) := by
  let L := F⟮(x : ℂ)⟯
  let M := K⟮(x : ℂ)⟯
  have hx : (x : ℂ) ∈ KAb K := KAb_le_restrictScalars F K x.property
  obtain ⟨_,_⟩ := finite_abelian_of_complex_commute (abelian_algebraic (mem_KAb.mp x.property))
    (commute_of_mem_abelian (KAb F) x.property)
  obtain ⟨_,_⟩ := finite_abelian_of_complex_commute (abelian_algebraic (mem_KAb.mp hx))
    (commute_of_mem_abelian (KAb K) hx)
  let : NumberField L := NumberField.of_module_finite F L
  let : NumberField M := NumberField.of_module_finite K M
  have hL : L ≤ KAb F := adjoin_simple_le_iff.mpr x.property
  have hM : M ≤ KAb K := adjoin_simple_le_iff.mpr hx
  have h : L ≤ M.restrictScalars F := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K _)
  let z : L := ⟨x,mem_adjoin_simple_self F _⟩
  rw [recK_eq_artin_inv, recK_eq_artin_inv, ← map_inv]
  exact (artin_layer hM t⁻¹ (inclusion h z)).trans
    ((artin_norm_layer h t⁻¹ z).trans (artin_layer hL (IdeleGroup.norm F K t⁻¹) z).symm)

/-- Fixing the compositum over `K` is equivalent to fixing the original
field over `F` by the idelic norm. The field need not be finite. -/
theorem fixes_adjoin_iff {E : IntermediateField F ℂ} (hE : E ≤ KAb F) (t : IdeleGroup K) :
    Fixes (recK K t) (adjoin K (E : Set ℂ)) ↔ Fixes (recK F (IdeleGroup.norm F K t)) E := by
  constructor
  · intro h x hx
    let y := KAbInclusion F K x
    have hy : (y : ℂ) ∈ adjoin K (E : Set ℂ) := subset_adjoin K (E : Set ℂ) (a := (x : ℂ)) hx
    exact Subtype.ext ((recK_norm_apply t x).symm.trans (congrArg Subtype.val (h y hy)))
  · intro h
    rw [fixes_iff_le _ (adjoin_le_KAb K hE), adjoin_le_iff]
    intro z hz
    let x : KAb F := ⟨z,hE hz⟩
    let y := KAbInclusion F K x
    apply (mem_lift y).mpr
    change recK K t y = y
    exact Subtype.ext ((recK_norm_apply t x).trans (congrArg Subtype.val (h x hz)))

end Tower

theorem fixes_adjoin_KAb_iff (F : Type) [Field F] [NumberField F] [Algebra F K]
    [Algebra F ℂ] [IsScalarTower F K ℂ] (t : IdeleGroup K) :
    Fixes (recK K t) (adjoin K (KAb F : Set ℂ)) ↔ recK F (IdeleGroup.norm F K t) = 1 := by
  rw [fixes_adjoin_iff (le_refl (KAb F))]
  exact ⟨fun h => AlgEquiv.ext fun x => h x x.property, fun h x _ => by rw [h]; rfl⟩

theorem fixes_realAbelian_iff (t : IdeleGroup K) :
    Fixes (recK K t) (realAbelian K) ↔ recK (Plus K) (IdeleGroup.norm (Plus K) K t) = 1 :=
  fixes_adjoin_KAb_iff (Plus K) t

#print axioms adjoin_le_KAb
#print axioms realAbelian_le_KAb
#print axioms recK_norm_apply
#print axioms fixes_adjoin_iff
#print axioms fixes_adjoin_KAb_iff
#print axioms fixes_realAbelian_iff
end TorsionFields.Geometry.Wei
