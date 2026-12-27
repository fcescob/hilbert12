import Research.Geometry.Weights
import DivisionPoints.RayGroup.Density

/-! Passing from signed principal ray relations to unrestricted powered
weight laws on ideals away from the level. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField
open scoped Classical nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D]

/-- Field elements in the signed ray, not just global integral units. -/
abbrev principalRayUnits (m : Modulus K) : Subgroup Kˣ := SignedIntersection.rayUnits m

variable {m l : Modulus K} {α : Kˣ} {a b : Id K}

@[simp] lemma mem_principalRayUnits : α ∈ principalRayUnits m ↔ RayCongruentOne m (α : K) :=
  Iff.rfl

lemma principalRayUnits_mul_val (x y : principalRayUnits m) :
    ((x * y).val : K) = (x.val : K) * (y.val : K) := rfl

lemma principalRayUnits_inv_val (x : principalRayUnits m) :
    ((x⁻¹).val : K) = (x.val : K)⁻¹ := Units.val_inv_eq_inv_val _

lemma principalRayUnits_le (h : m.Divides l) : principalRayUnits l ≤ principalRayUnits m :=
  fun _ hα => rayCongruentOne_of_divides h hα

/-- A signed ray generator is a ratio of two integral ideals in the *kernel*
of the ray class map. Multiplying both by a representative of their common
inverse class preserves the specified generator exactly. -/
theorem exists_principalRatio_of_ray (h : RayCongruentOne m (α : K)) :
    ∃ a b : PrimeTo m, PrincipalRatio (awayId a) (awayId b) α ∧
      idealClass m a = 1 ∧ idealClass m b = 1 := by
  obtain ⟨x,y,hx,hy,hxy,hyu,hsub⟩ := h.1
  have hxu : IsUnit (Ideal.Quotient.mk m.finite x) := by
    rw [Ideal.Quotient.eq.mpr hsub]
    exact hyu
  let A : PrimeTo m := ⟨Ideal.span {x}, (span_singleton_mem_primeTo_iff m x).mpr ⟨hx,hxu⟩⟩
  let B : PrimeTo m := ⟨Ideal.span {y}, (span_singleton_mem_primeTo_iff m y).mpr ⟨hy,hyu⟩⟩
  have he : (A.val : Fractional K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) * (B.val : Fractional K) := by
    dsimp only [A,B]
    rw [FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton,hxy,
      div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hy)]
  have hc := (DivisionPoints.RayGroup.idealClass_eq_iff A B).mpr ⟨_,h,he⟩
  obtain ⟨C,_,hC⟩ := idealClass_exists_integral_coprime_aux m 1 one_ne_zero (idealClass m B)⁻¹
  refine ⟨A*C,B*C,?_,by rw [map_mul,hc,hC,mul_inv_cancel],by rw [map_mul,hC,mul_inv_cancel]⟩
  rw [principalRatio_iff]
  simp only [awayId,Submonoid.coe_mul,FractionalIdeal.coeIdeal_mul,he,mul_assoc]

/-- The factor two kills every prescribed real sign. -/
def principalRayExponent (m : Modulus K) : ℕ := Nat.card (𝓞 K ⧸ m.finite)ˣ * 2

lemma principalRayExponent_pos (m : Modulus K) : 0 < principalRayExponent m :=
  Nat.mul_pos Nat.card_pos (by decide)

/-- Only the principal fractional ideal must be prime to the level; no
integrality condition is needed on its chosen generator. -/
theorem pow_mem_principalRayUnits (h : toPrincipalIdeal (𝓞 K) K α ∈ FractionalAway m) :
    α ^ principalRayExponent m ∈ principalRayUnits m := by
  obtain ⟨x,y,hx,hy,hxy,hxu,hy1⟩ :=
    exists_cap_fraction_of_principal m ⟨_,h⟩ (coe_toPrincipalIdeal α)
  refine ⟨⟨x ^ principalRayExponent m, y ^ principalRayExponent m, pow_ne_zero _ hx,
    pow_ne_zero _ hy, ?_, ?_, ?_⟩, ?_⟩
  · rw [Units.val_pow_eq_pow_val,hxy,div_pow,map_pow,map_pow]
  · rw [map_pow,hy1,one_pow]
    exact isUnit_one
  · apply Ideal.Quotient.eq.mp
    rw [map_pow,map_pow,hy1,one_pow,principalRayExponent,pow_mul,← hxu.unit_spec,
      ← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,one_pow]
  · intro v _
    rw [Units.val_pow_eq_pow_val,map_pow,principalRayExponent,pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ ((map_ne_zero v).mpr α.ne_zero))

lemma PrincipalRatio.mem_fractionalAway (hr : PrincipalRatio a b α)
    (ha : a.val ∈ PrimeTo m) (hb : b.val ∈ PrimeTo m) :
    toPrincipalIdeal (𝓞 K) K α ∈ FractionalAway m := by
  rw [← hr,map_div]
  exact (FractionalAway m).div_mem
    (Subgroup.subset_closure ⟨⟨_,ha⟩,Units.ext (idealIdele_fractionalIdeal a).symm⟩)
    (Subgroup.subset_closure ⟨⟨_,hb⟩,Units.ext (idealIdele_fractionalIdeal b).symm⟩)

theorem PrincipalRatio.ray_pow (hr : PrincipalRatio a b α)
    (ha : a.val ∈ PrimeTo m) (hb : b.val ∈ PrimeTo m) :
    RayCongruentOne m ((α ^ principalRayExponent m : Kˣ) : K) :=
  pow_mem_principalRayUnits (hr.mem_fractionalAway ha hb)

namespace IdealCharacter

/-- Remove ideals meeting the given level, retaining the same total value function. -/
def restrictAway (χ : IdealCharacter K D) (m : Modulus K) : IdealCharacter K D where
  domain := χ.domain ⊓ (PrimeTo m).comap (Id K).subtype
  value := χ.value
  mul a ha b hb := χ.mul a ha.1 b hb.1

variable {χ : IdealCharacter K D}

@[simp] lemma mem_restrictAway : a ∈ (χ.restrictAway m).domain ↔
    a ∈ χ.domain ∧ a.val ∈ PrimeTo m := Iff.rfl

@[simp] lemma restrictAway_value : (χ.restrictAway m).value a = χ.value a := rfl

variable [NumberField D] {j : Emb K → K →ₐ[ℚ] D} {r N : ℕ} {n : Emb K → ℤ}

private lemma weightLaw_of_power (h : ∀ a ∈ χ.domain, ∀ b ∈ χ.domain, ∀ α : Kˣ,
    PrincipalRatio a b α → (χ.value (a^N) / χ.value (b^N)) ^ r = principalWeight j n (α^N)) :
    χ.WeightLaw j (r*N) ((N : ℤ) • n) := by
  intro a ha b hb α hr
  rw [mul_comm r,pow_mul,div_pow,← χ.pow ha,← χ.pow hb,h a ha b hb α hr,map_pow,
    principalWeight_zsmul]

/-- The power is independent of the character, the row and its denominator. -/
theorem weightLaw_of_ray_exponent (m : Modulus K) (ha : ∀ a ∈ χ.domain, a.val ∈ PrimeTo m)
    (h : ∀ a ∈ χ.domain, ∀ b ∈ χ.domain, ∀ α : Kˣ, PrincipalRatio a b α →
      RayCongruentOne m (α : K) → (χ.value a / χ.value b) ^ r = principalWeight j n α) :
    χ.WeightLaw j (r * principalRayExponent m) ((principalRayExponent m : ℤ) • n) := by
  apply weightLaw_of_power
  intro a h₁ b h₂ α hr
  exact h _ (χ.domain.pow_mem h₁ _) _ (χ.domain.pow_mem h₂ _) _ (hr.pow _)
    (hr.ray_pow (ha a h₁) (ha b h₂))

theorem weightLaw_of_ray (m : Modulus K) (ha : ∀ a ∈ χ.domain, a.val ∈ PrimeTo m)
    (h : ∀ a ∈ χ.domain, ∀ b ∈ χ.domain, ∀ α : Kˣ, PrincipalRatio a b α →
      RayCongruentOne m (α : K) → (χ.value a / χ.value b) ^ r = principalWeight j n α) :
    ∃ N : ℕ, 0 < N ∧ χ.WeightLaw j (r*N) ((N : ℤ) • n) :=
  ⟨_,principalRayExponent_pos m,weightLaw_of_ray_exponent m ha h⟩

/-- It suffices to test the ray law on the part of the domain away from a
deeper level. No condition on the original domain at the bad primes is needed. -/
theorem weightLaw_restrictAway_of_ray (hml : m.Divides l)
    (h : ∀ a b : PrimeTo l, awayId a ∈ χ.domain → awayId b ∈ χ.domain → ∀ α : Kˣ,
      PrincipalRatio (awayId a) (awayId b) α → RayCongruentOne m (α : K) →
      (χ.value (awayId a) / χ.value (awayId b)) ^ r = principalWeight j n α) :
    ∃ N : ℕ, 0 < N ∧ (χ.restrictAway l).WeightLaw j (r*N) ((N : ℤ) • n) := by
  apply weightLaw_of_ray (χ := χ.restrictAway l) m (fun _ ha => primeTo_le_of_divides hml ha.2)
  intro a ha b hb
  exact h ⟨_,ha.2⟩ ⟨_,hb.2⟩ ha.1 hb.1

/-- Even testing only pairs in the kernel of the ray class map suffices:
a further common power puts both ideals separately into that kernel. -/
theorem weightLaw_restrictAway_of_kernel (m : Modulus K)
    (h : ∀ a b : PrimeTo m, awayId a ∈ χ.domain → awayId b ∈ χ.domain →
      idealClass m a = 1 → idealClass m b = 1 → ∀ α : Kˣ,
      PrincipalRatio (awayId a) (awayId b) α → RayCongruentOne m (α : K) →
      (χ.value (awayId a) / χ.value (awayId b)) ^ r = principalWeight j n α) :
    ∃ N : ℕ, 0 < N ∧ (χ.restrictAway m).WeightLaw j (r*N) ((N : ℤ) • n) := by
  let N := principalRayExponent m * Nat.card (Hilbert12.RayClass m)
  have hk (a : PrimeTo m) : idealClass m (a^N) = 1 := by
    unfold N
    rw [map_pow,pow_mul,pow_card_eq_one']
  refine ⟨N,Nat.mul_pos (principalRayExponent_pos m) Nat.card_pos,weightLaw_of_power ?_⟩
  intro a ha b hb α hr
  have hu : α ^ N ∈ principalRayUnits m := by
    unfold N
    rw [pow_mul]
    exact (principalRayUnits m).pow_mem (hr.ray_pow ha.2 hb.2) _
  let A : PrimeTo m := ⟨a.val,ha.2⟩
  let B : PrimeTo m := ⟨b.val,hb.2⟩
  exact h (A^N) (B^N) (χ.domain.pow_mem ha.1 N) (χ.domain.pow_mem hb.1 N)
    (hk A) (hk B) _ (hr.pow N) hu

end IdealCharacter

#print axioms exists_principalRatio_of_ray
#print axioms PrincipalRatio.ray_pow
#print axioms IdealCharacter.weightLaw_of_ray
#print axioms IdealCharacter.weightLaw_restrictAway_of_ray
#print axioms IdealCharacter.weightLaw_restrictAway_of_kernel
end TorsionFields.Geometry
