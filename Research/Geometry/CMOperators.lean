import Research.Geometry.CMUnitGroup
import Research.Geometry.CMGenericSpace
import Research.Geometry.CMDenseLifts

/-! The finite corrected-unit quotient with its entire ideal action. The
calculation on prime-to-place torsion gives a scheme-theoretic Frobenius
identity even when the covering field or the group order is ramified. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex TauCeti.InvariantQuotient
open scoped Classical MonoidalCategory
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K}
  [CMType (field B)] {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom}

omit [Algebra K ℂ] in
lemma finiteNorm_unit (B : Row K) {u : FiniteIdeleGroup K}
    (hu : u ∈ FiniteIdeleGroup.integralSubgroup) :
    finiteNorm B u ∈ FiniteIdeleGroup.integralSubgroup := by
  obtain ⟨h,h'⟩ := mem_integralSubgroup_iff_integral.mp hu
  exact mem_integralSubgroup_iff_integral.mpr ⟨h.finiteNorm B,by rw [← map_inv]; exact h'.finiteNorm B⟩

omit [Algebra K ℂ] in
lemma supported_away {v : Place K} {n : ℕ} (hc : n.Coprime (norm v)) (u : (v.adicCompletion K)ˣ)
    (w : Place K) (hw : (n : 𝓞 K) ∈ w.asIdeal) : (IdeleGroup.finitePlaceIdele v u).2 w = 1 := by
  apply IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
  rintro rfl
  have h : IsCoprime (n : 𝓞 K) (norm w : 𝓞 K) := by
    simpa only [map_natCast] using hc.isCoprime.map (Int.castRingHom (𝓞 K))
  obtain ⟨a,b,e⟩ := h
  apply w.isPrime.one_notMem
  rw [← e]
  exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left a hw)
    (w.asIdeal.mul_mem_left b (ReturnComparison.norm_mem w))

namespace HasFormula
variable (H : HasFormula B G)

/-- The descended structure morphism is proper and flat independently of
the quotient projection's flatness. -/
lemma group_over (u : H.unitGroup) : (H.action u).hom ≫ G.spaceMap = G.spaceMap :=
  UnitMap.over_base u.property

abbrev structureMap : H.space ⟶ Base K := desc H.action G.spaceMap H.group_over

instance proper : IsProper H.structureMap := isProper_desc H.cover G.spaceMap H.group_over

lemma proj_structureMap : H.proj ≫ H.structureMap = G.spaceMap := projection_desc H.cover _ _

instance proj_finite : IsFinite H.proj :=
  isFinite_projection_of_locallyOfFiniteType H.cover G.spaceMap H.group_over

/-- Choose lifts independently; no multiplicative section of the absolute
Galois group onto its abelianization is being assumed. -/
def liftAut (a : Id K) : Gal(ℂ/K) :=
  (complex_restrict_surjective (KAb K) (recK K (idealIdele K a))).choose

lemma liftAut_spec (a : Id K) : (liftAut a).restrictNormal (KAb K) = recK K (idealIdele K a) :=
  (complex_restrict_surjective (KAb K) (recK K (idealIdele K a))).choose_spec

lemma exists_integral_operator (H : HasFormula B G) (a : Id K) :
    ∃ f, Acts G (liftAut a) (finiteNorm B (idealIdele K a).2) ((Integral.idealIdele a).finiteNorm B) f :=
  H.realize _ _ _ (corrects_finiteNorm B (liftAut_spec a).symm)

def operator (a : Id K) := (H.exists_integral_operator a).choose

lemma operator_acts (a : Id K) : Acts G (liftAut a) (finiteNorm B (idealIdele K a).2)
    ((Integral.idealIdele a).finiteNorm B) (H.operator a) :=
  (H.exists_integral_operator a).choose_spec

lemma operator_carries (a : Id K) : Carries B G (finiteNorm B (idealIdele K a).2) (H.operator a) :=
  ⟨_,_,corrects_finiteNorm B (liftAut_spec a).symm,H.operator_acts a⟩

lemma operator_over (a : Id K) : H.operator a ≫ G.spaceMap = G.spaceMap := (H.operator_acts a).over_base

lemma operator_invariant (a : Id K) (u : H.unitGroup) :
    (H.action u).hom ≫ H.operator a ≫ H.proj = H.operator a ≫ H.proj :=
  H.preserves (H.operator_carries a) u.property

lemma operator_one : H.operator 1 ≫ H.proj = H.proj := by
  have h := H.operator_carries 1
  rw [map_one,Prod.snd_one,map_one] at h
  exact (H.eq_proj h ⟨1,.one,Corrects.one B,Acts.id G⟩).trans (Category.id_comp _)

lemma operator_mul (a b : Id K) :
    H.operator (a*b) ≫ H.proj = H.operator a ≫ H.operator b ≫ H.proj := by
  have h := H.operator_carries (a*b)
  rw [map_mul,Prod.snd_mul,map_mul] at h
  exact (H.eq_proj h ((H.operator_carries a).comp (H.operator_carries b))).trans (Category.assoc ..)

abbrev endomorphism (a : Id K) : H.space ⟶ H.space :=
  descEnd H.cover (H.operator a) (H.operator_invariant a)

lemma operator_proj (a : Id K) : H.operator a ≫ H.proj = H.proj ≫ H.endomorphism a :=
  (projection_descEnd H.cover (H.operator a) (H.operator_invariant a)).symm

lemma unit_fixes (v : Place K) (n : ℕ) (hn : n ≠ 0) (hc : n.Coprime (norm v))
    (P : 𝟙_ _ ⟶ G.X) (hp : n • P = 0) (γ : Gal(ℂ/K)) (u : (v.adicCompletion K)ˣ)
    (hu : u ∈ (v.adicCompletionIntegers K).units)
    (he : γ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePlaceIdele v u)) :
    specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ H.proj = P.left ≫ G.q.left ≫ H.proj := by
  let t := IdeleGroup.finitePlaceIdele v u
  have ht : t.2 ∈ FiniteIdeleGroup.integralSubgroup := by
    apply (FiniteIdeleGroup.mem_integralSubgroup_iff t.2).mpr
    intro w
    change IdeleGroup.finiteComponent w (IdeleGroup.finitePlaceIdele v u) ∈ _
    by_cases hw : w = v
    · subst w; rwa [IdeleGroup.finitePlaceIdele_finiteComponent_same]
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w u hw]
    exact Subgroup.one_mem _
  have hx := finiteNorm_unit B ht
  have co : Corrects B γ (finiteNorm B t.2) := corrects_finiteNorm B he.symm
  obtain ⟨f,hf⟩ := H.realize _ _ (.of_mem_integralSubgroup hx) co
  have hu' := H.invariant (f := f) ⟨γ,_,hx,co,hf⟩
  have hn' := residueMod_finiteNorm_eq_one B hn (.of_mem_integralSubgroup ht) (supported_away hc u)
  have h := reassoc_of% hf.2 n hn P hp
  rw [residueAction_eq_smul _ _ _ (hn'.trans (map_one _).symm),one_smul] at h
  simpa only [hu'] using (h H.proj).symm

lemma prime_action (v : Place K) (n : ℕ) (hn : n ≠ 0) (hc : n.Coprime (norm v))
    (P : 𝟙_ _ ⟶ G.X) (hp : n • P = 0) :
    (P.left ≫ G.q.left ≫ H.proj) ≫ H.endomorphism (primeId v) =
      specMap (liftAut (primeId v)).toRingHom ≫ P.left ≫ G.q.left ≫ H.proj := by
  have hzero : ∀ w : Place K, (n : 𝓞 K) ∈ w.asIdeal → (idealIdele K (primeId v)).2 w = 1 := by
    rw [idealIdele_primeId,IdeleGroup.finitePrimeIdele]
    exact supported_away hc _
  have he := residueMod_finiteNorm_eq_one B hn (Integral.idealIdele (primeId v)) hzero
  have h := (H.operator_acts (primeId v)).2 n hn P hp
  rw [residueAction_eq_smul _ _ _ (he.trans (map_one _).symm),one_smul] at h
  rw [Category.assoc,Category.assoc,← H.operator_proj,← Category.assoc G.q.left,
    ← Category.assoc,h,Category.assoc,Category.assoc]

theorem frobenius (v : Place K) : FrobeniusAt H.structureMap (H.endomorphism (primeId v)) v := by
  apply Wild.frobeniusAt_quotient H.cover G.A.hom H.structureMap H.proj_structureMap
  apply G.denseLifts_of_recK _ _ H.proj_structureMap _ v (H.unit_fixes v) (liftAut (primeId v)) _
  · exact H.prime_action v
  · rw [liftAut_spec,idealIdele_primeId]

/-- A proper integral Frobenius system for every input admitting its formula. -/
def model : Model K := quotientModel H.cover G.spaceMap H.group_over H.operator
  H.operator_invariant H.operator_over H.operator_one H.operator_mul H.frobenius

instance proper_model : IsProper H.model.π := H.proper

theorem dim : H.model.dim = ↑(Fintype.card (InfinitePlace (field B))) :=
  (quotientModel_dim H.cover G.spaceMap H.group_over H.operator H.operator_invariant
    H.operator_over H.operator_one H.operator_mul H.frobenius).trans G.spaceMap_dim

#print axioms unit_fixes
#print axioms prime_action
#print axioms frobenius
#print axioms model
#print axioms dim
end HasFormula
end TorsionFields.Geometry.CMModel
