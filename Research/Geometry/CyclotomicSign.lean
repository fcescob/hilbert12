import Research.Geometry.CyclotomicRay

noncomputable section
namespace TorsionFields.Geometry
open GlobalClassFieldTheory.Reciprocity
open scoped Classical NumberField IsMulCommutative ComplexConjugate

attribute [local instance] cyclotomicRatAbelian

private def negativeInfinity : IdeleGroup ℚ := (-1, 1)

private lemma arch_artin {L : Type} [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    {a : IdeleGroup ℚ} (ha : a.2 = 1) :
    globalArtinMonoidHom (L := L) a =
      chosenInfinitePlaceArtinMonoidHom (L := L) Rat.infinitePlace
        (IdeleGroup.infiniteComponent Rat.infinitePlace a) := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique,
    show (default : NumberField.InfinitePlace ℚ) = Rat.infinitePlace from Subsingleton.elim _ _]
  refine mul_eq_left.mpr (finprod_eq_one_of_forall_eq_one fun v => ?_)
  rw [IdeleGroup.finiteComponent_apply, ha]
  exact map_one _

private lemma negativeInfinity_conj {L : Type} [Field L] [NumberField L] [IsAbelianGalois ℚ L] :
    NumberField.ComplexEmbedding.IsConj (chosenInfinitePlaceAbove (L := L) Rat.infinitePlace).embedding
      (globalArtinMonoidHom (L := L) negativeInfinity) := by
  rw [arch_artin (show negativeInfinity.2 = 1 from rfl)]
  let w := chosenInfinitePlaceAbove (L := L) Rat.infinitePlace
  by_cases hu : w.IsUnramified ℚ
  · have hr : w.IsReal := (NumberField.InfinitePlace.isUnramified_iff.mp hu).resolve_right
      (NumberField.InfinitePlace.not_isComplex_iff_isReal.mpr (rationalInfinitePlace_isReal _))
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hu]
    exact NumberField.ComplexEmbedding.isReal_iff.mp (NumberField.InfinitePlace.isReal_iff.mp hr)
  · exact chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified Rat.infinitePlace hu

private lemma negativeInfinity_apply {n : ℕ} [NeZero n] {z : CyclotomicField n ℚ}
    (hz : z ^ n = 1) : rationalCyclo n negativeInfinity z = z⁻¹ := by
  let φ := (chosenInfinitePlaceAbove (L := CyclotomicField n ℚ) Rat.infinitePlace).embedding
  have he : conj (φ z) = φ (rationalCyclo n negativeInfinity z) :=
    DFunLike.congr_fun (negativeInfinity_conj (L := CyclotomicField n ℚ)) z
  have hn : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hz, map_one]) (NeZero.ne n)
  apply φ.injective
  rw [map_inv₀, ← he, Complex.inv_def, Complex.normSq_eq_norm_sq, hn, one_pow, inv_one,
    Complex.ofReal_one, mul_one]

private def realValue (a : IdeleGroup ℚ) : ℝ :=
  NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    (IdeleGroup.infiniteComponent Rat.infinitePlace a).val

private lemma fixed_of_positive {a : IdeleGroup ℚ} (ha : a.2 = 1) (hp : 0 < realValue a) :
    FixesRoots a := by
  intro n _ z _
  unfold rationalCyclo
  rw [arch_artin ha, chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos _
    Rat.isReal_infinitePlace _ hp]
  rfl

private lemma fixed_or_twist {a : IdeleGroup ℚ} (ha : FinitePrincipal a) :
    FixesRoots a ∨ FixesRoots (a * negativeInfinity) := by
  obtain ⟨q,hq⟩ := ha
  let b := a / IdeleGroup.principalIdele ℚ q
  have hb : b.2 = 1 := div_eq_one.mpr hq
  have hne : realValue b ≠ 0 := (map_ne_zero
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)).mpr
    (Units.ne_zero _)
  have he (n : ℕ) [NeZero n] : rationalCyclo n b = rationalCyclo n a := by
    unfold b
    rw [map_div, rationalCyclo, globalArtinMonoidHom_principalIdele, div_one]
  rcases hne.lt_or_gt with hn | hp
  · right
    have hb' : (b * negativeInfinity).2 = 1 := by rw [Prod.snd_mul, hb, one_mul]; rfl
    have hp : 0 < realValue (b * negativeInfinity) := by
      unfold realValue
      rw [map_mul, show IdeleGroup.infiniteComponent Rat.infinitePlace negativeInfinity = -1 from rfl,
        mul_neg_one, Units.val_neg, map_neg]
      exact neg_pos.mpr hn
    intro n _ z hz
    have h := fixed_of_positive hb' hp n z hz
    rwa [map_mul, he, ← map_mul] at h
  · left
    intro n _ z hz
    rw [← he]
    exact fixed_of_positive hb hp n z hz

/-- The ambiguity left by discarding the real component is a *single* inversion at
all levels, including products of distinct prime powers. -/
theorem finitePrincipal_iff_root_action (a : IdeleGroup ℚ) :
    FinitePrincipal a ↔ FixesRoots a ∨
      ∀ (n : ℕ) [NeZero n] (z : CyclotomicField n ℚ), z ^ n = 1 → rationalCyclo n a z = z⁻¹ := by
  constructor
  · intro ha
    refine (fixed_or_twist ha).imp_right fun h n _ z hz => ?_
    have he := h n z hz
    rw [map_mul, AlgEquiv.mul_apply, negativeInfinity_apply hz, map_inv₀] at he
    exact inv_injective (he.trans (inv_inv z).symm)
  · rintro (h | h)
    · exact h.finitePrincipal
    · have h' : FixesRoots (a * negativeInfinity) := by
        intro n _ z hz
        rw [map_mul, AlgEquiv.mul_apply, negativeInfinity_apply hz, map_inv₀, h n z hz, inv_inv]
      obtain ⟨q,hq⟩ := h'.finitePrincipal
      exact ⟨q, (mul_one a.2).symm.trans hq⟩

#print axioms finitePrincipal_iff_root_action
end TorsionFields.Geometry
