import Research.Geometry.CMCertificate
import Research.Geometry.CMCompareTorsionAbsolute
import Research.Geometry.CMLieCompare
import Research.Geometry.CMMarkedPoints

/-! Read arithmetic Frobenius at a degree-one prime on the coefficient ring
and simultaneously on all prime-to-residue-characteristic division points. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing

variable {K : Type} [Field K] [Algebra K ℂ] {v : Place K} {V : ValuationSubring ℂ}
  {γ : Gal(ℂ/K)} [Fact (norm v).Prime] [CharP (ResidueField V) (norm v)]

/-- The arithmetic Frobenius on the coefficient field agrees with the
power map after reduction, for the actual embedding used by the model. -/
theorem AbsoluteFrobAt.base_identity (hγ : AbsoluteFrobAt v V γ)
    (L : IntermediateField K ℂ) [NumberField L] [IsGalois K L] :
    specMap (iterateFrobenius (ResidueField V) (norm v) 1) ≫
        specMap ((residue V).comp (integerEmbedding V L.val.toRingHom)) =
      specMap ((residue V).comp (integerEmbedding V L.val.toRingHom)) ≫
        baseAut (γ.restrictNormal L) := by
  let i := integerEmbedding V L.val.toRingHom
  let ρ := (residue V).comp i
  let s := RingOfIntegers.mapRingHom (γ.restrictNormal L).toRingHom
  have e : (iterateFrobenius (ResidueField V) (norm v) 1).comp ρ = ρ.comp s := by
    apply RingHom.ext
    intro x
    have alg : IsAlgebraic ℚ (i x : ℂ) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : L)).algHom L.val.toRingHom.toRatAlgHom
    obtain ⟨y, hy, hr⟩ := hγ (i x) alg
    have eq : i (s x) = y := Subtype.ext ((γ.restrictNormal_commutes L (x : L)).trans hy.symm)
    change iterateFrobenius (ResidueField V) (norm v) 1 (residue V (i x)) = residue V (i (s x))
    rw [iterateFrobenius_def, pow_one, eq, hr]
  exact (ModelDescent.spMap_comp_eq e).trans (ModelDescent.spMap_comp_eq rfl).symm

variable [NumberField K] {E : Type} [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel E L L.val.toRingHom}

/-- A single geometric scalar equation determines the comparison on every
prime-to-characteristic level. Only the finite field of definition of that
level is used in each application of the specialization theorem. -/
theorem Comparisons.actsAway_of_absoluteFrobAt (C : Comparisons K G)
    (hγ : AbsoluteFrobAt v V γ) {a : 𝓞 E}
    (frob : absFrobenius (l := norm v) 1 (G.special V) ≫ (G.specialProjection V).left ≫
        C.back (γ.restrictNormal L) = (a • 𝟙 (G.special V)).left ≫ (G.specialProjection V).left) :
    C.ActsAway γ (norm v) a := by
  have compat : γ.toRingHom.comp L.val.toRingHom = L.val.toRingHom.comp (γ.restrictNormal L).toRingHom :=
    RingHom.ext fun x ↦ (γ.restrictNormal_commutes L x).symm
  intro n hn cop x hx
  obtain ⟨D, _, _, factor⟩ := G.exists_marked_torsion_field K hn
  obtain ⟨P, hP⟩ := factor x hx
  rw [← Category.assoc x.left]
  exact C.compare_torsion_of_special_frobenius (γ.restrictNormal L) γ compat
    (G.specialProjection_cartesian V) frob cop x hx D.val.toRingHom P hP
    (hγ.isFrobeniusOn D.val.toRingHom)

#print axioms AbsoluteFrobAt.base_identity
#print axioms Comparisons.actsAway_of_absoluteFrobAt
end TorsionFields.Geometry.CMModel
