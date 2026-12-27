import Research.Geometry.CMRealization

/-! Full levels of the integral CM quotient. At a fixed level the field of a
single generating point is the field of the entire marking. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.HasFormula
open AlgebraicGeometry CategoryTheory NumberField IntermediateField New CMReflex
open scoped Classical MonoidalCategory
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} [CMType (field B)]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom} (H : HasFormula B G)

/-- The field of a full `n`-torsion marking modulo the finite group of
semilinear automorphisms of the integral model. -/
def levelField (n : ℕ) : IntermediateField K ℂ :=
  ⨆ P : {P : 𝟙_ _ ⟶ G.X // n • P = 0}, H.model.pointField (H.point P.val)

lemma levelField_mono {m n : ℕ} (hmn : m ∣ n) : H.levelField m ≤ H.levelField n := by
  obtain ⟨d,rfl⟩ := hmn
  apply iSup_le
  intro P
  exact le_iSup_of_le (⟨P.val,by rw [mul_comm,mul_smul,P.property,smul_zero]⟩ :
    {Q : 𝟙_ _ ⟶ G.X // (m*d) • Q = 0}) le_rfl

lemma levelPoint_le {n : ℕ} (P : 𝟙_ _ ⟶ G.X) (hp : n • P = 0) :
    H.model.pointField (H.point P) ≤ H.levelField n :=
  le_iSup_of_le (⟨P,hp⟩ : {Q : 𝟙_ _ ⟶ G.X // n • Q = 0}) le_rfl

lemma levelField_le {n : ℕ} (hn : n ≠ 0) : H.levelField n ≤ H.model.finiteField := by
  apply iSup_le
  intro P
  have ho := (H.finite_point_iff P.val).mpr ⟨n,hn,P.property⟩
  exact (H.model.fieldOf_le_iff _ _).mp le_rfl _ (H.model.defined_of_finiteOrbit ho) ho

/-- Every arithmetic sheet contributes only translates, whose point fields
lie in the field of the original marking. -/
theorem iSup_levelField (hB : HalfRow B) :
    (⨆ n : ℕ, ⨆ (_ : n ≠ 0), H.levelField n) = rowField B := by
  rw [← H.periodicField hB,H.model.periodicField_eq_finiteField]
  refine le_antisymm (iSup_le fun n => iSup_le fun hn => H.levelField_le hn) ?_
  apply (H.model.fieldOf_le_iff _ _).mpr
  intro Q _ ho
  obtain ⟨P,n,a,hn,hp,rfl⟩ := H.finite_point_translate Q ho
  exact (H.model.pointField_act_le a (H.point P)).trans
    ((H.levelPoint_le P hp).trans (le_iSup₂_of_le n hn le_rfl))

private lemma fixes_point_iff {n : ℕ} (hn : n ≠ 0) (P : 𝟙_ _ ⟶ G.X) (hp : n • P = 0)
    (γ : Gal(ℂ/K)) : Fixes (γ.restrictNormal (KAb K)) (H.model.pointField (H.point P)) ↔
      H.model.change γ.toAlgHom (H.point P) = H.point P := by
  rw [H.model.change_eq_iff]
  constructor
  · intro h z hz
    let x : KAb K := ⟨z,H.model.finiteField_le_KAb ((H.levelField_le hn) ((H.levelPoint_le P hp) hz))⟩
    exact (AlgEquiv.restrictNormal_apply (KAb K) γ x).symm.trans (congrArg Subtype.val (h x hz))
  · intro h z hz
    exact Subtype.ext ((AlgEquiv.restrictNormal_apply _ γ z).trans (h z hz))

/-- An isomorphism carrying the generator to its conjugate carries every
point of that level, including the origin, to the corresponding conjugate. -/
private lemma carries_level {n : ℕ} (P : 𝟙_ _ ⟶ G.X)
    (hgen : ∀ Q : 𝟙_ _ ⟶ G.X, n • Q = 0 → ∃ a : 𝓞 (field B), a • P = Q)
    (γ : Gal(ℂ/K)) (h : H.model.change γ.toAlgHom (H.point P) = H.point P) :
    ∃ f, UnitMap B G f ∧ ∀ Q : 𝟙_ _ ⟶ G.X, n • Q = 0 →
      Q.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ Q.left ≫ G.q.left := by
  have he : specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ H.proj = P.left ≫ G.q.left ≫ H.proj :=
    congrArg Subtype.val h
  obtain ⟨f,hf,eq⟩ := (H.proj_eq_iff (P.left ≫ G.q.left)
    (specMap γ.toRingHom ≫ P.left ≫ G.q.left)).mp (by simpa only [Category.assoc] using he.symm)
  rw [Category.assoc] at eq
  refine ⟨f,hf,fun Q hQ => ?_⟩
  obtain ⟨a,rfl⟩ := hgen Q hQ
  obtain ⟨_,_,_,_,act⟩ := hf
  rw [← reassoc_of% G.complexPoint_mulMap a P,G.mulMap_commute act.1,
    reassoc_of% eq,G.complexPoint_mulMap]

lemma fixed_point_of_unit {f : G.A.left ⟶ G.A.left} (hf : UnitMap B G f) (γ : Gal(ℂ/K))
    (P : 𝟙_ _ ⟶ G.X) (hp : P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ P.left ≫ G.q.left) :
    H.model.change γ.toAlgHom (H.point P) = H.point P := by
  apply Subtype.ext
  change specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ H.proj = P.left ≫ G.q.left ≫ H.proj
  simpa only [Category.assoc,H.invariant hf] using congrArg (· ≫ H.proj) hp.symm

theorem level_generator {n : ℕ} (hn : n ≠ 0) :
    ∃ P : 𝟙_ _ ⟶ G.X, n • P = 0 ∧
      (∀ Q : 𝟙_ _ ⟶ G.X, n • Q = 0 → ∃ a : 𝓞 (field B), a • P = Q) ∧
      H.levelField n = H.model.pointField (H.point P) := by
  obtain ⟨P,hP,_,hgen⟩ := generator_of_free (G.complex_free n (Nat.pos_of_ne_zero hn))
  have hl := (H.levelField_le hn).trans H.model.finiteField_le_KAb
  refine ⟨P,hP,hgen,le_antisymm ?_ (H.levelPoint_le P hP)⟩
  apply iSup_le
  intro Q
  apply (le_iff_recK_fixes ((H.levelPoint_le Q.val Q.property).trans hl)
    ((H.levelPoint_le P hP).trans hl)).mpr
  intro u hu
  obtain ⟨γ,hγ⟩ := complex_restrict_surjective (KAb K) (recK K u)
  have hres : γ.restrictNormal (KAb K) = recK K u := hγ
  rw [← hres] at hu ⊢
  obtain ⟨f,hf,he⟩ := H.carries_level P hgen γ ((H.fixes_point_iff hn P hP γ).mp hu)
  exact (H.fixes_point_iff hn Q.val Q.property γ).mpr
    (H.fixed_point_of_unit hf γ Q.val (he Q.val Q.property))

theorem fixes_level_iff {n : ℕ} (hn : n ≠ 0) (γ : Gal(ℂ/K)) :
    Fixes (γ.restrictNormal (KAb K)) (H.levelField n) ↔
      ∃ f, UnitMap B G f ∧ ∀ Q : 𝟙_ _ ⟶ G.X, n • Q = 0 →
        Q.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ Q.left ≫ G.q.left := by
  obtain ⟨P,hP,hgen,h⟩ := H.level_generator hn
  rw [h,H.fixes_point_iff hn P hP γ]
  exact ⟨H.carries_level P hgen γ,fun ⟨_,hf,he⟩ => H.fixed_point_of_unit hf γ P (he P hP)⟩

theorem finite_abelian_level {n : ℕ} (hn : n ≠ 0) :
    FiniteDimensional K (H.levelField n) ∧ IsAbelianGalois K (H.levelField n) := by
  obtain ⟨P,hP,_,he⟩ := H.level_generator hn
  have ho := (H.finite_point_iff P).mpr ⟨n,hn,hP⟩
  have hd := H.model.defined_of_finiteOrbit ho
  rw [he]
  exact ⟨(H.model.defined_iff _).mp hd,H.model.finiteOrbit_abelian _ hd ho⟩

#print axioms iSup_levelField
#print axioms level_generator
#print axioms fixes_level_iff
#print axioms finite_abelian_level
end TorsionFields.Geometry.CMModel.HasFormula
