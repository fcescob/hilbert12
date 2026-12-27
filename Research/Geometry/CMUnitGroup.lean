import Research.Geometry.CMFormula
import Research.Geometry.CMAffineCover
import Research.Geometry.QuotientModel

/-! The quotient group includes all corrected unit maps. Keeping only the
maps with multiplier one would not kill inertia on prime-to-place torsion. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex TauCeti.InvariantQuotient
open scoped Classical
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K}
  [CMType (field B)] {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom}
  {x y : FiniteIdeleGroup (field B)} {f g : G.A.left ⟶ G.A.left}
  {γ δ : Gal(ℂ/K)}

/-- Carrying a multiplier is independent of the chosen lift of reciprocity
once the target is quotiented by the corrected units. -/
def Carries (B : Row K) [CMType (field B)] (G : GoodModel (field B) L L.val.toRingHom)
    (x : FiniteIdeleGroup (field B)) (f : G.A.left ⟶ G.A.left) : Prop :=
  ∃ (γ : Gal(ℂ/K)) (hx : Integral x), Corrects B γ x ∧ Acts G γ x hx f

lemma Carries.comp (hf : Carries B G x f) (hg : Carries B G y g) : Carries B G (x*y) (f ≫ g) := by
  obtain ⟨γ,hx,hc,ha⟩ := hf
  obtain ⟨δ,hy,hd,hb⟩ := hg
  exact ⟨γ*δ,hx.mul hy,hc.mul hd,ha.comp hb⟩

lemma Acts.cast {hx : Integral x} (hf : Acts G γ x hx f) (he : γ = δ) (e : x = y) (hy : Integral y) :
    Acts G δ y hy f := by subst δ; subst y; exact hf

lemma Acts.over_base {hx : Integral x} (hf : Acts G γ x hx f) :
    f ≫ G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) = G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) := by
  rw [← Category.assoc,hf.1.over,Category.assoc]
  exact congrArg (G.A.hom ≫ ·) (baseAut_over _)

lemma UnitMap.over_base (hf : UnitMap B G f) :
    f ≫ G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) = G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)) := by
  obtain ⟨_,_,_,_,ha⟩ := hf
  exact ha.over_base

lemma UnitMap.id (B : Row K) [CMType (field B)] (G : GoodModel (field B) L L.val.toRingHom) :
    UnitMap B G (𝟙 _) := ⟨1,1,Subgroup.one_mem _,Corrects.one B,Acts.id G⟩

lemma UnitMap.comp (hf : UnitMap B G f) (hg : UnitMap B G g) : UnitMap B G (f ≫ g) := by
  obtain ⟨γ,x,hx,hc,ha⟩ := hf
  obtain ⟨δ,y,hy,hd,hb⟩ := hg
  exact ⟨γ*δ,x*y,Subgroup.mul_mem _ hx hy,hc.mul hd,ha.comp hb⟩

namespace HasFormula
variable (H : HasFormula B G)
include H

lemma unit_inverse (hf : UnitMap B G f) : ∃ g, UnitMap B G g ∧ f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨γ,x,hx,hc,ha⟩ := hf
  have hy := FiniteIdeleGroup.integralSubgroup.inv_mem hx
  obtain ⟨g,hg⟩ := H.realize _ _ (.of_mem_integralSubgroup hy) hc.inv
  exact ⟨g,⟨_,_,hy,hc.inv,hg⟩,
    ((ha.comp hg).cast (mul_inv_cancel _) (mul_inv_cancel _) .one).unique (Acts.id G),
    ((hg.comp ha).cast (inv_mul_cancel _) (inv_mul_cancel _) .one).unique (Acts.id G)⟩

lemma unit_isIso (hf : UnitMap B G f) : IsIso f := by
  obtain ⟨u,_,e,e'⟩ := H.unit_inverse hf
  exact ⟨⟨u,e,e'⟩⟩

/-- All integral linear automorphisms supplied by unit idèles. -/
def unitGroup (H : HasFormula B G) : Subgroup (CategoryTheory.Aut G.A.left) where
  carrier := {u | UnitMap B G u.hom}
  one_mem' := UnitMap.id B G
  mul_mem' := fun {a b} ha hb => UnitMap.comp hb ha
  inv_mem' := by
    intro a ha
    obtain ⟨u,hu,he,_⟩ := H.unit_inverse ha
    have : IsIso a.hom := a.isIso_hom
    have e : a.inv = u := (cancel_epi a.hom).mp (a.hom_inv_id.trans he.symm)
    exact show UnitMap B G a.inv from e.symm ▸ hu

instance finite_unitGroup : Finite H.unitGroup := by
  let : Finite {f | UnitMap B G f} := H.finite.to_subtype
  exact Finite.of_injective (fun a : H.unitGroup => (⟨a.val.hom,a.property⟩ : {f | UnitMap B G f}))
    fun _ _ he => Subtype.ext (Iso.ext (congrArg Subtype.val he))

abbrev action : H.unitGroup →* CategoryTheory.Aut G.A.left := H.unitGroup.subtype

theorem cover : HasInvariantAffineCover H.action := hasInvariantAffineCover G.A H.action

abbrev space := quotient H.action
abbrev proj : G.A.left ⟶ H.space := projection H.action H.cover

lemma invariant (hf : UnitMap B G f) : f ≫ H.proj = H.proj := by
  have := H.unit_isIso hf
  let u : H.unitGroup := ⟨asIso f,hf⟩
  exact asIso_hom_projection H.cover u

lemma proj_eq_iff (P Q : Spec (.of ℂ) ⟶ G.A.left) :
    P ≫ H.proj = Q ≫ H.proj ↔ ∃ f, UnitMap B G f ∧ P ≫ f = Q := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (projection_eq_iff H.cover P Q).mp h
    exact ⟨_,a.property,ha⟩
  · rintro ⟨f,hf,rfl⟩
    rw [Category.assoc,H.invariant hf]

/-- Same multiplier gives equal quotient maps, even when the lift of the
arithmetic automorphism is changed at an arbitrarily large field layer. -/
theorem eq_proj (hf : Carries B G x f) (hg : Carries B G x g) : f ≫ H.proj = g ≫ H.proj := by
  obtain ⟨γ,hx,hc,ha⟩ := hf
  obtain ⟨δ,_,hd,hb⟩ := hg
  have hi := hd.inv.mul hc
  rw [inv_mul_cancel] at hi
  obtain ⟨u,hu⟩ := H.realize _ _ .one hi
  have hm : UnitMap B G u := ⟨_,1,Subgroup.one_mem _,hi,hu⟩
  have he := ((hb.comp hu).cast (mul_inv_cancel_left δ γ) (mul_one _) hx).unique ha
  rw [← he,Category.assoc,H.invariant hm]

/-- An integral multiplier normalizes the action, without any cancellation
by that multiplier in the special fibre. -/
theorem preserves (hf : Carries B G x f) (hg : UnitMap B G g) :
    g ≫ f ≫ H.proj = f ≫ H.proj := by
  obtain ⟨γ,y,hy,hc,ha⟩ := hg
  obtain ⟨δ,hx,hd,hb⟩ := hf
  let σ := δ⁻¹ * γ * δ
  have hs : σ.restrictNormal (KAb K) = γ.restrictNormal (KAb K) := by
    change AlgEquiv.restrictNormalHom (KAb K) (δ⁻¹ * γ * δ) = AlgEquiv.restrictNormalHom (KAb K) γ
    rw [map_mul,map_mul,map_inv,mul_assoc,mul_comm' (AlgEquiv.restrictNormalHom (KAb K) γ),
      inv_mul_cancel_left]
  have hi := hc.of_restrict_eq hs.symm
  obtain ⟨u,hu⟩ := H.realize σ y (.of_mem_integralSubgroup hy) hi
  have he : δ * σ = γ * δ := by rw [show σ = _ from rfl,← mul_assoc, mul_inv_cancel_left]
  have he' := ((hb.comp hu).cast he (mul_comm _ _) ((Integral.of_mem_integralSubgroup hy).mul hx)).unique
    (ha.comp hb)
  have hm : UnitMap B G u := ⟨_,_,hy,hi,hu⟩
  rw [← Category.assoc,← he',Category.assoc,H.invariant hm]

end HasFormula
#print axioms HasFormula.unit_isIso
#print axioms HasFormula.finite_unitGroup
#print axioms HasFormula.proj_eq_iff
#print axioms HasFormula.eq_proj
#print axioms HasFormula.preserves
end TorsionFields.Geometry.CMModel
