import Universal.Artin
import Universal.ReadTuple

namespace TorsionFields.Ground
open Hilbert12 NumberField IsDedekindDomain
open scoped TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- At one prime of the unramified field the residue action already determines
its arithmetic Frobenius: the quotient of two lifts belongs to inertia. -/
private lemma frobenius_unique_at {L : IntermediateField K ℂ} [FiniteDimensional K L]
    [IsGalois K L] {p : Ideal (𝓞 K)} [p.IsPrime] (q : Ideal (𝓞 L)) [q.IsPrime]
    [q.LiesOver p] {σ τ : Gal(L/K)} (hσ : ∀ x : 𝓞 L, σ • x - x ^ p.absNorm ∈ q)
    (hτ : IsArithmeticFrobenius L p τ) : σ = τ := by
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨he, h⟩ := hτ q inferInstance (q.over_def p).symm
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p q Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p q,
    ← Subgroup.eq_bot_iff_card, Subgroup.eq_bot_iff_forall] at he
  apply mul_inv_eq_one.mp
  apply he
  rw [Ideal.mem_inertia]
  intro x
  have ht (y : 𝓞 L) : τ • y - y ^ p.absNorm ∈ q := h y
  have hd := q.sub_mem (hσ (τ⁻¹ • x)) (ht (τ⁻¹ • x))
  rw [sub_sub_sub_cancel_right, smul_inv_smul] at hd
  rw [mul_smul]
  exact hd

/-- A Frobenius lift from any auxiliary field containing the ray field has the
ideal class as its label, even if the auxiliary field is ramified at `P`. -/
theorem classOf_lift (m : Modulus K) (P : PrimeTo m) (hp : P.val.IsPrime)
    {E : IntermediateField K ℂ} [NumberField E] (hle : ray m ≤ E)
    {w : HeightOneSpectrum (𝓞 E)} [w.asIdeal.LiesOver P.val] {σ : Gal(ℂ/K)}
    (s : LocalFrobenius.Lift ⟨P.val, hp, P.2.1⟩ w σ) :
    Ray.classOf m σ = idealClass m P := by
  let := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower K (ray m) E := .of_algebraMap_eq' rfl
  let q := w.asIdeal.under (𝓞 (ray m))
  have : q.LiesOver P.val := by
    refine ⟨?_⟩
    unfold q
    rw [Ideal.under_under]
    exact w.asIdeal.over_def P.val
  apply ((cft K).artinEquiv m).injective
  rw [Ray.artin_classOf]
  refine frobenius_unique_at q ?_ ((cft K).frobenius m P hp)
  intro x
  let i := algebraMap (𝓞 (ray m)) (𝓞 E)
  have hc : i (σ.restrictNormal (ray m) • x) = RingOfIntegers.mapRingHom s.τ.toRingHom (i x) := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    change (σ.restrictNormal (ray m) (x : ray m) : ℂ) = (s.τ (i x : E) : ℂ)
    rw [← s.extendsTo, AlgEquiv.restrictNormal_apply]
    rfl
  change i (σ.restrictNormal (ray m) • x - x ^ P.val.absNorm) ∈ w.asIdeal
  rw [map_sub, map_pow, hc]
  exact s.congr _

end TorsionFields.Ground
