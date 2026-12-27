import Research.Geometry.Base

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Induction by adjoining one prime ideal on the right. -/
theorem Id.induction {P : Id K → Prop} (a : Id K) (one : P 1)
    (step : ∀ b v, P b → P (b * primeId v)) : P a := by
  suffices ∀ I : Ideal (𝓞 K), ∀ h : I ∈ (Ideal (𝓞 K))⁰, P ⟨I, h⟩ from this a.val a.property
  intro I
  induction I using induction_on_prime with
  | h₁ => exact fun h ↦ False.elim (nonZeroDivisors.ne_zero h rfl)
  | h₂ I hI =>
    rw [hI.eq_one]
    exact fun _ ↦ one
  | h₃ I p hI hp ih =>
    rw [mul_comm]
    let b : Id K := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
    exact fun _ ↦ step b (.ofPrime hp) (ih b.property)

/-- Prime factors with multiplicity, regarded as places of `K`. -/
def Id.primes (a : Id K) : Multiset (Place K) :=
  (normalizedFactors a.val).attach.map fun v ↦
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor _ v.property)

lemma Id.primes_map (a : Id K) :
    (primes a).map HeightOneSpectrum.asIdeal = normalizedFactors a.val := by
  rw [primes, Multiset.map_map]
  exact Multiset.attach_map_val _

@[simp] lemma Id.primes_primeId (v : Place K) : primes (primeId v) = {v} := by
  apply Multiset.map_injective HeightOneSpectrum.asIdeal_injective
  rw [primes_map, Multiset.map_singleton]
  exact (normalizedFactors_irreducible v.prime.irreducible).trans (by rw [normalize_eq])

@[simp] lemma Id.primes_one : primes (1 : Id K) = 0 := by
  apply Multiset.map_injective HeightOneSpectrum.asIdeal_injective
  rw [primes_map, Multiset.map_zero]
  exact normalizedFactors_one

lemma Id.primes_mul (a b : Id K) : primes (a * b) = primes a + primes b := by
  apply Multiset.map_injective HeightOneSpectrum.asIdeal_injective
  rw [Multiset.map_add, primes_map, primes_map, primes_map]
  exact normalizedFactors_mul (nonZeroDivisors.coe_ne_zero a) (nonZeroDivisors.coe_ne_zero b)

variable {X : Scheme.{0}} (f : Place K → (X ⟶ X))

/-- A commuting family extends to the action of all nonzero integral ideals. -/
theorem exists_idealAction (hf : ∀ v w, f v ≫ f w = f w ≫ f v) :
    ∃ ψ : Id K → (X ⟶ X), (∀ v, ψ (primeId v) = f v) ∧ ψ 1 = 𝟙 X ∧
      ∀ a b, ψ (a * b) = ψ a ≫ ψ b := by
  let g : Place K → End X := f
  have comm (s : Multiset (Place K)) : {x | x ∈ s.map g}.Pairwise Commute := by
    intro x hx y hy _
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy
    exact hf w v
  let prod (s : Multiset (Place K)) : End X := (s.map g).noncommProd (comm s)
  have add (s t) : prod (s + t) = prod s * prod t := by
    simp only [prod, Multiset.map_add, Multiset.noncommProd_add]
  refine ⟨fun a ↦ prod (Id.primes a), ?_, ?_, ?_⟩
  · intro v
    change prod (Id.primes (primeId v)) = g v
    rw [Id.primes_primeId, ← Multiset.cons_zero]
    simp only [prod, Multiset.map_cons, Multiset.map_zero, Multiset.noncommProd_cons,
      Multiset.noncommProd_empty, mul_one]
  · change prod (Id.primes 1) = 1
    rw [Id.primes_one]
    simp only [prod, Multiset.map_zero, Multiset.noncommProd_empty]
  · intro a b
    change prod (Id.primes (a * b)) = prod (Id.primes b) * prod (Id.primes a)
    rw [mul_comm a b, Id.primes_mul, add]

/-- The extension remains relative to the same base. -/
theorem exists_idealAction_over {S : Scheme.{0}} (π : X ⟶ S)
    (hf : ∀ v w, f v ≫ f w = f w ≫ f v) (hπ : ∀ v, f v ≫ π = π) :
    ∃ ψ : Id K → (X ⟶ X), (∀ v, ψ (primeId v) = f v) ∧ ψ 1 = 𝟙 X ∧
      (∀ a b, ψ (a * b) = ψ a ≫ ψ b) ∧ ∀ a, ψ a ≫ π = π := by
  obtain ⟨ψ, hp, ho, hm⟩ := exists_idealAction f hf
  refine ⟨ψ, hp, ho, hm, fun a ↦ Id.induction (P := fun b ↦ ψ b ≫ π = π) a ?_ ?_⟩
  · rw [ho, Category.id_comp]
  · intro b v ih
    rw [hm, hp, Category.assoc, hπ, ih]

#print axioms exists_idealAction_over
end TorsionFields.Geometry
