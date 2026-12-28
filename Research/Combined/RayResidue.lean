import Research.Combined.Transitions

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Polynomial
open scoped Classical

/-- The constant-term test on integral elements is lying over, applied to the
image of polynomial evaluation. -/
private theorem constant_test_iff {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (p : Ideal R) [p.IsPrime] (a : S) :
    (∀ f : R[X], aeval a f = 0 → f.coeff 0 ∈ p) ↔
      ∃ q : Ideal S, q.IsPrime ∧ q.under R = p ∧ a ∈ q := by
  constructor
  · intro h
    let e := aeval (R := R) a
    let g := e.rangeRestrict
    let J := p.comap (constantCoeff : R[X] →+* R)
    have hJ : J.IsPrime := Ideal.IsPrime.comap _
    have hk : RingHom.ker g ≤ J := by
      intro f hf
      exact h f (congrArg Subtype.val (RingHom.mem_ker.mp hf))
    have hg : Function.Surjective g := e.rangeRestrict_surjective
    have hi : (J.map g).IsPrime := Ideal.map_isPrime_of_surjective hg hk
    have : Algebra.IsIntegral e.range S := Algebra.IsIntegral.tower_top R
    obtain ⟨q⟩ : Nonempty ((J.map g).primesOver S) := inferInstance
    have hq (f : R[X]) : aeval a f ∈ q.val ↔ f.coeff 0 ∈ p := by
      change g f ∈ q.val.under e.range ↔ f ∈ J
      rw [← q.val.over_def (J.map g), ← Ideal.mem_comap,
        Ideal.comap_map_of_surjective' _ hg, sup_eq_left.mpr hk]
    refine ⟨q.val, inferInstance, ?_, ?_⟩
    · ext x
      change algebraMap R S x ∈ q.val ↔ x ∈ p
      simpa only [aeval_C, coeff_C_zero] using hq (C x)
    · simpa only [aeval_X, coeff_X_zero, Ideal.zero_mem, iff_true] using hq X
  · rintro ⟨q, _, rfl, ha⟩ f hf
    change algebraMap R S (f.coeff 0) ∈ q
    have he := congrArg (Ideal.Quotient.mk q) hf
    rw [aeval_def, hom_eval₂, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      eval₂_at_zero, RingHom.comp_apply, map_zero (Ideal.Quotient.mk q)] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he

variable {K : Type} [Field K] [Algebra K ℂ]

private theorem smallAt_mul_iff {p : Ideal (𝓞 K)} [hp : p.IsPrime]
    {c : 𝓞 K} (hc : c ∉ p) (z : ℂ) :
    SmallAt p (((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) c * z) ↔ SmallAt p z := by
  constructor
  · intro h f hf
    have hh := h (f.scaleRoots c) (scaleRoots_eval₂_eq_zero _ hf)
    rw [coeff_scaleRoots] at hh
    exact (hp.mem_or_mem hh).resolve_right fun h' => hc (hp.mem_of_pow_mem _ h')
  · intro h f hf
    have hh := h (f.comp (C c * X)) (by rw [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]; exact hf)
    rwa [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X, mul_zero,
      ← coeff_zero_eq_eval_zero] at hh

private theorem smallAt_integer_iff {E : IntermediateField K ℂ} [NumberField E]
    (p : Ideal (𝓞 K)) [p.IsPrime] (a : 𝓞 E) :
    SmallAt p ((a : E) : ℂ) ↔
      ∃ q : Ideal (𝓞 E), q.IsPrime ∧ q.under (𝓞 K) = p ∧ a ∈ q := by
  rw [← constant_test_iff]
  let ι := (algebraMap E ℂ).comp (algebraMap (𝓞 E) E)
  have hi : Function.Injective ι := (algebraMap E ℂ).injective.comp (fun _ _ => RingOfIntegers.ext)
  unfold SmallAt
  apply forall_congr'
  intro f
  rw [← map_eq_zero_iff ι hi, aeval_def, hom_eval₂]
  rfl
variable [NumberField K]


/-- At every prime above `p`, the cleared difference reduces to zero exactly
when the two field elements agree after applying Frobenius. The same integer
clears their denominators and that of the inverse difference. -/
private theorem frobenius_difference {E : IntermediateField K ℂ}
    {p : Ideal (𝓞 K)} {σ : E ≃ₐ[K] E} (hσ : IsArithmeticFrobenius E p σ)
    {d : ℤ} (hd : (d : 𝓞 K) ∉ p) {x y : E} (a b : 𝓞 E)
    (ha : (a : E) = d * x) (hb : (b : E) = d * y)
    (hinv : IsIntegral ℤ ((d : E) * (y - σ x)⁻¹))
    (q : Ideal (𝓞 E)) (hq : q.IsPrime) (hqp : q.under (𝓞 K) = p) :
    (d : 𝓞 E) ^ p.absNorm * b - d * a ^ p.absNorm ∈ q ↔ σ x = y := by
  let τ := RingOfIntegers.mapRingHom σ.toRingHom
  have hdq : (d : 𝓞 E) ∉ q := by
    rw [← hqp, Ideal.mem_under, map_intCast] at hd
    exact hd
  have hres (t : 𝓞 E) : Ideal.Quotient.mk q (τ t) = Ideal.Quotient.mk q (t ^ p.absNorm) :=
    Ideal.Quotient.eq.mpr ((hσ q hq hqp).2 t)
  rw [← Ideal.Quotient.eq, map_mul, map_mul, ← hres, ← hres, map_intCast τ,
    mul_right_inj' (show Ideal.Quotient.mk q (d : 𝓞 E) ≠ 0 from
      mt Ideal.Quotient.eq_zero_iff_mem.mp hdq), Ideal.Quotient.eq]
  have he : algebraMap (𝓞 E) E (b - τ a) = d * (y - σ x) := by
    rw [map_sub]
    change (b : E) - σ (a : E) = _
    rw [hb, ha, map_mul, map_intCast, mul_sub]
  constructor
  · intro h
    by_contra hne
    let t : 𝓞 E := ⟨_, hinv⟩
    have hm : (b - τ a) * t = (d : 𝓞 E) ^ 2 := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 E) E ((b - τ a) * t) = algebraMap (𝓞 E) E _
      rw [map_mul, he, map_pow, map_intCast]
      change _ * ((d : E) * (y - σ x)⁻¹) = _
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), mul_one, sq]
    exact hdq (hq.mem_of_pow_mem 2 (hm ▸ q.mul_mem_right t h))
  · intro h
    have hz : b - τ a = 0 := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 E) E (b - τ a) = algebraMap (𝓞 E) E 0
      rw [he, h, sub_self, mul_zero, map_zero]
    exact hz ▸ q.zero_mem

private theorem smallAt_frobenius {E : IntermediateField K ℂ} [NumberField E]
    {p : Ideal (𝓞 K)} [hp : p.IsPrime] {σ : E ≃ₐ[K] E} (hσ : IsArithmeticFrobenius E p σ)
    {d : ℤ} (hd : (d : 𝓞 K) ∉ p) {x y : E} (hx : IsIntegral ℤ ((d : E) * x))
    (hy : IsIntegral ℤ ((d : E) * y)) (hinv : IsIntegral ℤ ((d : E) * (y - σ x)⁻¹)) :
    SmallAt p ((y : ℂ) - (x : ℂ) ^ p.absNorm) ↔ σ x = y := by
  let a : 𝓞 E := ⟨_, hx⟩
  let b : 𝓞 E := ⟨_, hy⟩
  let u := (d : 𝓞 E) ^ p.absNorm * b - d * a ^ p.absNorm
  have hc : (d : 𝓞 K) ^ (p.absNorm + 1) ∉ p := fun h => hd (hp.mem_of_pow_mem _ h)
  have hu : ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) ((d : 𝓞 K) ^ (p.absNorm + 1)) *
      ((y : ℂ) - (x : ℂ) ^ p.absNorm) = ((u : E) : ℂ) := by
    change _ = algebraMap E ℂ (algebraMap (𝓞 E) E u)
    have ea : algebraMap (𝓞 E) E a = d * x := rfl
    have eb : algebraMap (𝓞 E) E b = d * y := rfl
    unfold u
    simp only [map_sub, map_pow, map_mul, map_intCast, ea, eb, mul_pow]
    rw [pow_succ, IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
    ring
  rw [← smallAt_mul_iff hc, hu, smallAt_integer_iff]
  have h := frobenius_difference hσ hd (x := x) (y := y) a b rfl rfl hinv
  constructor
  · rintro ⟨q, hq, hqp, huq⟩
    exact (h q hq hqp).mp huq
  · intro he
    obtain ⟨q⟩ : Nonempty (p.primesOver (𝓞 E)) := inferInstance
    have hqp : q.val.under (𝓞 K) = p := (q.val.over_def p).symm
    exact ⟨q.val, inferInstance, hqp, (h q.val inferInstance hqp).mpr he⟩

/-- A single threshold excludes denominators and collisions for every pair
of inputs and every possible Artin action on the ray field. -/
theorem ray_residue (C : ClassFieldTheory K) (m : Modulus K) (T : Set ℂ)
    (hT : T.Finite) (hE : T ⊆ C.rayField m) :
    ∃ B : ℕ, ∀ P : PrimeTo m, P.val.absNorm.Prime → B < P.val.absNorm →
      ∀ x, ∀ hx : x ∈ T, ∀ y ∈ T,
        SmallAt P.val (y - x ^ P.val.absNorm) ↔ (C.artin m P ⟨x, hE hx⟩ : ℂ) = y := by
  let E := C.rayField m
  have : FiniteDimensional K E := (C.finiteAbelian m).1
  have : NumberField E := NumberField.of_module_finite K E
  have : Algebra.IsAlgebraic ℤ E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).mpr (NumberField.isAlgebraic E)
  let S : Set E := Subtype.val ⁻¹' T
  have hS : S.Finite := hT.preimage Subtype.val_injective.injOn
  have hU := (hS.prod (hS.prod (Set.finite_univ (α := E ≃ₐ[K] E)))).image
    (fun z => (z.1 - z.2.2 z.2.1)⁻¹)
  obtain ⟨d, hd, ht⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (hS.union hU).toFinset
  simp only [Set.Finite.mem_toFinset, zsmul_eq_mul] at ht
  refine ⟨d.natAbs, fun P hp hB x hx y hy => ?_⟩
  have : P.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp)
  have hdp : (d : 𝓞 K) ∉ P.val := by
    intro h
    apply hB.not_ge
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    rw [← Int.natCast_dvd, ← Ideal.mem_span_singleton, Ideal.span_singleton_absNorm hp,
      Ideal.mem_comap, algebraMap_int_eq]
    exact h
  let x' : E := ⟨x, hE hx⟩
  let y' : E := ⟨y, hE hy⟩
  have hf : IsArithmeticFrobenius E P.val (C.artin m P) := C.frobenius m P inferInstance
  have he := smallAt_frobenius hf hdp (x := x') (y := y') (ht x' (.inl hx)) (ht y' (.inl hy))
    (ht _ (.inr ⟨(y', x', C.artin m P), ⟨hy, hx, Set.mem_univ _⟩, rfl⟩))
  exact he.trans Subtype.ext_iff

end TorsionFields.Combined
