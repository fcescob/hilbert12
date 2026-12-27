import Research.Geometry.StalkFrobeniusBase
import Research.Geometry.StalkFiniteLoop

/-! From the affine Frobenius identity to the local endomorphisms at special points. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing PrimeSpectrum
open ReturnComparison

variable {O : Type} [CommRing O] {X : Scheme.{0}}

/-- The coefficient map to the local ring of a scheme over an affine base. -/
abbrev stalkBase (π : X ⟶ Spec (CommRingCat.of O)) (y : X) : O →+* X.presheaf.stalk y :=
  (Spec.preimage (X.fromSpecStalk y ≫ π)).hom

lemma sp_stalkBase (π : X ⟶ Spec (CommRingCat.of O)) (y : X) :
    sp (stalkBase π y) = X.fromSpecStalk y ≫ π := Spec.map_preimage _

lemma comap_stalkBase (π : X ⟶ Spec (CommRingCat.of O)) (y : X) :
    comap (stalkBase π y) (closedPoint (X.presheaf.stalk y)) = π y := by
  change sp (stalkBase π y) _ = _
  rw [sp_stalkBase]
  exact congrArg π Scheme.fromSpecStalk_closedPoint

lemma stalkBase_isLocalHom [IsLocalRing O] {π : X ⟶ Spec (CommRingCat.of O)} {y : X}
    (hy : π y = closedPoint O) : IsLocalHom (stalkBase π y) :=
  ((local_hom_TFAE (stalkBase π y)).out 1 5).mpr
    (congrArg PrimeSpectrum.asIdeal ((comap_stalkBase π y).trans hy))

variable {π : X ⟶ Spec (CommRingCat.of O)} {f : X ⟶ X} {p : O} {Q : ℕ} {y : X}

lemma loop_stalkBase (ho : f ≫ π = π) (hy : f y = y) (a : O) :
    loop f y hy (stalkBase π y a) = stalkBase π y a := by
  suffices (loop f y hy).comp (stalkBase π y) = stalkBase π y from RingHom.congr_fun this a
  apply sp_inj
  rw [sp_comp, sp_stalkBase, ← Category.assoc, loop_fromSpecStalk, Category.assoc, ho]

/-- Congruence modulo the image of the uniformizer, rather than modulo the
maximal ideal or the radical of the special fiber. -/
theorem Reduces.loop_congr (h : Reduces π f p Q) (hy : f y = y) (a : X.presheaf.stalk y) :
    loop f y hy a - a ^ Q ∈ Ideal.span {stalkBase π y p} := by
  let e : Spec (CommRingCat.of (X.presheaf.stalk y)) ⟶ X := X.fromSpecStalk y
  have : Mono e := inferInstanceAs (Mono (X.fromSpecStalk y))
  exact h.congr e (stalkBase π y) (sp_stalkBase π y).symm _ (loop_fromSpecStalk f y hy) a

/-- Local data at any point above `p`, without a finiteness hypothesis on `f`. -/
theorem Reduces.special (h : Reduces π f p Q) (hy : p ∈ (π y).asIdeal) :
    ∃ hfix : f y = y, f ⁻¹' {y} = {y} ∧
      stalkBase π y p ∈ maximalIdeal (X.presheaf.stalk y) ∧
      (∀ a, loop f y hfix (stalkBase π y a) = stalkBase π y a) ∧
      ∀ a, loop f y hfix a - a ^ Q ∈ Ideal.span {stalkBase π y p} := by
  refine ⟨h.apply_eq hy, h.preimage_singleton hy, ?_, loop_stalkBase h.over _, h.loop_congr _⟩
  rwa [← comap_stalkBase π y] at hy

variable {K : Type} [Field K] [NumberField K] [IsLocalRing O]

/-- Geometric formulation for a base morphism whose closed point is `v`. -/
theorem baseEnd_reduces_of_closedPoint (Y : Model K) (v : Place K)
    (g : Spec (CommRingCat.of O) ⟶ Base K) (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hp : maximalIdeal O = Ideal.span {p}) {e n : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) (hd : e ∣ n) :
    Reduces (pullback.snd Y.π g) (Y.baseEnd g (primeId v ^ n)) p (norm v ^ n) := by
  obtain ⟨j, rfl⟩ := Spec.map_surjective g
  apply baseEnd_reduces_of_dvd Y v j.hom _ hp hcard hd
  intro a ha
  exact (residue_eq_zero_iff _).mpr ((congrArg PrimeSpectrum.asIdeal hv).ge ha)

/-- In particular, every positive return power divisible by the residue
degree supplies the local Frobenius data, with exponent strictly above one. -/
theorem baseEnd_special (Y : Model K) (v : Place K)
    (g : Spec (CommRingCat.of O) ⟶ Base K) (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hp : maximalIdeal O = Ideal.span {p}) {e n : ℕ}
    (hcard : Nat.card (ResidueField O) = norm v ^ e) (hd : e ∣ n) (hn : 0 < n)
    (y : (pullback Y.π g : Scheme)) (hy : pullback.snd Y.π g y = closedPoint O) :
    let F := Y.baseEnd g (primeId v ^ n)
    let i := stalkBase (pullback.snd Y.π g) y
    1 < norm v ^ n ∧ ∃ hfix : F y = y, F ⁻¹' {y} = {y} ∧
      i p ∈ maximalIdeal ((pullback Y.π g).presheaf.stalk y) ∧
      (∀ a, loop F y hfix (i a) = i a) ∧
      ∀ a, loop F y hfix a - a ^ (norm v ^ n) ∈ Ideal.span {i p} := by
  refine ⟨one_lt_pow₀ ?_ hn.ne', (baseEnd_reduces_of_closedPoint Y v g hv hp hcard hd).special ?_⟩
  · let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    rw [norm, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  · rw [hy]
    change p ∈ maximalIdeal O
    rw [hp]
    exact Ideal.subset_span rfl

#print axioms Reduces.loop_congr
#print axioms Reduces.special
#print axioms baseEnd_reduces_of_closedPoint
#print axioms baseEnd_special

end TorsionFields.Geometry.Disk
