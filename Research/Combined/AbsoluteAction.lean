import Research.Combined.AbsoluteActionUnits
import Research.Geometry.CMFrobWord

/-! From prime-norm congruences on a finite family of algebraic numbers to
membership in the signed ray field and its arithmetic Artin action. -/
noncomputable section
namespace TorsionFields.Combined
open Hilbert12 NumberField IntermediateField Filter TorsionFields.Geometry IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma eventually_large_norm (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ v : Place K in cofinite, N < v.asIdeal.absNorm := by
  apply eventually_cofinite.mpr
  simp only [not_lt]
  exact Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le _

variable [Algebra L ℂ]

/-- The arithmetic Frobenius congruence extends from integers to fractions whose
rational denominator is smaller than the residue characteristic. -/
private lemma frob_fraction {v : Place K} {w : Place L} {σ : Gal(L/K)} (hf : FrobAt v w σ)
    (hp : v.asIdeal.absNorm.Prime) (x : L) (hd : Algebra.natDenominator x < v.asIdeal.absNorm)
    {V : ValuationSubring ℂ} (hw : Centered V w.asIdeal)
    (hpV : V.valuation (v.asIdeal.absNorm : ℂ) < 1) :
    V.valuation (algebraMap L ℂ (σ x) - (algebraMap L ℂ x) ^ v.asIdeal.absNorm) < 1 := by
  let d := Algebra.natDenominator x
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ x)
  have hdV : V.valuation (d : ℂ) = 1 :=
    valuation_natCast_eq_one_of_lt hp hx.natDenominator_ne_zero hd V hpV
  have hi := Algebra.isIntegral_natDenominator_smul x
  rw [nsmul_eq_mul] at hi
  let y : 𝓞 L := ⟨(d : L) * x, hi⟩
  have hxV : V.valuation (algebraMap L ℂ x) ≤ 1 := by
    have hb := V.valuation_le_one (CMModel.integerEmbedding V (algebraMap L ℂ) y)
    change V.valuation (algebraMap L ℂ ((d : L) * x)) ≤ 1 at hb
    rwa [map_mul, map_natCast, map_mul, hdV, one_mul] at hb
  have integral (z : 𝓞 L) :
      V.valuation (algebraMap L ℂ (σ (z : L)) - (algebraMap L ℂ (z : L)) ^ v.asIdeal.absNorm) < 1 := by
    have hz := (hw _).mpr (hf.2 z)
    change V.valuation (algebraMap L ℂ (algebraMap (𝓞 L) L (σ • z - z ^ Geometry.norm v))) < 1 at hz
    rw [map_sub, map_pow, map_sub, map_pow] at hz
    exact hz
  have hy := integral y
  change V.valuation (algebraMap L ℂ (σ ((d : L) * x)) -
    (algebraMap L ℂ ((d : L) * x)) ^ v.asIdeal.absNorm) < 1 at hy
  simp only [map_mul, map_natCast, mul_pow] at hy
  have hd' := integral (d : 𝓞 L)
  change V.valuation (algebraMap L ℂ (σ (algebraMap (𝓞 L) L d)) -
    (algebraMap L ℂ (algebraMap (𝓞 L) L d)) ^ v.asIdeal.absNorm) < 1 at hd'
  simp only [map_natCast] at hd'
  have he : V.valuation (((d : ℂ) - (d : ℂ) ^ v.asIdeal.absNorm) *
      (algebraMap L ℂ x) ^ v.asIdeal.absNorm) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le hxV)).trans_lt hd'
  have hs := V.valuation.map_sub_lt hy he
  rwa [sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, hdV, one_mul] at hs

variable [Algebra K ℂ] [IsScalarTower K L ℂ]

/-- Two distinct candidates for a conjugate are separated at every prime above
all sufficiently large rational primes. -/
private lemma eventually_frob_equal (σ : Gal(L/K)) (x y : L) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Place L, v.asIdeal.absNorm.Prime → FrobAt v w σ →
      (∀ V : ValuationSubring ℂ, Centered V v.asIdeal →
        V.valuation (algebraMap L ℂ y - (algebraMap L ℂ x) ^ v.asIdeal.absNorm) < 1) → σ x = y := by
  by_cases he : σ x = y
  · exact .of_forall fun _ _ _ _ _ => he
  have ha : IsAlgebraic ℚ (algebraMap L ℂ (σ x - y)) :=
    (IsAlgebraic.of_finite ℚ (σ x - y)).algHom (algebraMap L ℂ).toRatAlgHom
  obtain ⟨N, hN⟩ := valuation_eq_one_of_large_prime _ ha
    ((map_ne_zero (algebraMap L ℂ)).mpr (sub_ne_zero.mpr he))
  filter_upwards [eventually_large_norm K N, eventually_large_norm K (Algebra.natDenominator x)]
    with v hn hd w hp hf h
  obtain ⟨V, hV⟩ := CMModel.exists_valuation_center w (algebraMap L ℂ)
  have hw : Centered V w.asIdeal := by
    intro z
    rw [← hV, RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, V.valuation_lt_one_iff]
    rfl
  have hv : Centered V v.asIdeal := by
    intro z
    have := hf.1
    rw [IsScalarTower.algebraMap_apply K L ℂ (z : K)]
    exact (hw (algebraMap (𝓞 K) (𝓞 L) z)).trans (Ideal.mem_of_liesOver _ _ z).symm
  have hpV : V.valuation (v.asIdeal.absNorm : ℂ) < 1 := by
    simpa using (hv _).mpr v.asIdeal.absNorm_mem
  have hs := V.valuation.map_sub_lt (frob_fraction hf hp x hd hw hpV) (h V hv)
  rw [sub_sub_sub_cancel_right, ← map_sub, hN _ hp hn V hpV] at hs
  exact (lt_irrefl _ hs).elim

variable {α : Type} [Finite α]

/-- On the ray field the restriction is determined by the residue congruence
at just one prime: its inertia group is trivial there. -/
private lemma frob_restriction (C : Hilbert12.ClassFieldTheory K) (m : Modulus K)
    [FiniteDimensional K (C.rayField m)] [IsGalois K (C.rayField m)]
    {D : IntermediateField K ℂ} [NumberField D] (i : C.rayField m ≤ D)
    {v : Place K} {w : Place D} {σ : Gal(D/K)} (hf : FrobAt v w σ)
    (hc : v.asIdeal ⊔ m.finite = ⊤) :
    restrictContained i σ = C.artinEquiv m (idealClass m ⟨v.asIdeal, v.ne_bot, hc⟩) := by
  have : NumberField (C.rayField m) := NumberField.of_module_finite K _
  obtain ⟨u, hu⟩ := hf.comap (inclusion i) (τ := restrictContained i σ)
    (fun z => Subtype.ext (restrictContained_apply_coe i σ z))
  have := hu.1
  let P : PrimeTo m := ⟨v.asIdeal, v.ne_bot, hc⟩
  let τ := C.artinEquiv m (idealClass m P)
  obtain ⟨he, ht⟩ := C.frobenius m P v.isPrime u.asIdeal u.isPrime hu.1.over.symm
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal u.asIdeal (Gal(C.rayField m/K)),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(C.rayField m/K)) v.asIdeal u.asIdeal,
    ← Subgroup.eq_bot_iff_card, Subgroup.eq_bot_iff_forall] at he
  apply mul_inv_eq_one.mp
  apply he
  rw [Ideal.mem_inertia]
  intro x
  have ht' (z : 𝓞 (C.rayField m)) : τ • z - z ^ Geometry.norm v ∈ u.asIdeal := ht z
  have h := u.asIdeal.sub_mem (hu.2 (τ⁻¹ • x)) (ht' (τ⁻¹ • x))
  rw [sub_sub_sub_cancel_right, smul_inv_smul] at h
  rw [mul_smul]
  exact h

private lemma layer_action (C : Hilbert12.ClassFieldTheory K) (m : Modulus K)
    [FiniteDimensional K (C.rayField m)] [IsGalois K (C.rayField m)]
    {D : IntermediateField K ℂ} [NumberField D] [IsGalois K D] (i : C.rayField m ≤ D)
    (ρ : RayClass m →* Function.End α) (g : α → D)
    (h : ∀ a, ∃ N : ℕ, ∀ P : PrimeTo m, P.val.absNorm.Prime → N < P.val.absNorm →
      ∀ V : ValuationSubring ℂ, Centered V P.val →
        V.valuation ((g (ρ (idealClass m P) a) : ℂ) - (g a : ℂ) ^ P.val.absNorm) < 1)
    (σ : Gal(D/K)) : ∀ a, σ (g a) = g (ρ ((C.artinEquiv m).symm (restrictContained i σ)) a) := by
  let r := ρ.comp ((C.artinEquiv m).symm.toMonoidHom.comp (restrictContained i))
  have hsep : ∀ᶠ v : Place K in cofinite, ∀ τ : Gal(D/K), ∀ a b : α, ∀ w : Place D,
      v.asIdeal.absNorm.Prime → FrobAt v w τ → (∀ V : ValuationSubring ℂ, Centered V v.asIdeal →
        V.valuation ((g b : ℂ) - (g a : ℂ) ^ v.asIdeal.absNorm) < 1) → τ (g a) = g b :=
    eventually_all.mpr fun τ => eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_frob_equal τ (g a) (g b)
  choose N hN using h
  have hlarge : ∀ᶠ v : Place K in cofinite, ∀ a, N a < v.asIdeal.absNorm :=
    eventually_all.mpr fun a => eventually_large_norm K (N a)
  have hgood : ∀ᶠ v : Place K in cofinite, ∀ (w : Place D) (τ : Gal(D/K)),
      v.asIdeal.absNorm.Prime → FrobAt v w τ → ∀ a, τ (g a) = g (r τ a) := by
    filter_upwards [hsep, hlarge, (Ideal.finite_factors m.finite_ne_bot).eventually_cofinite_notMem]
      with v hs hl hm w τ hp hf a
    have hc : v.asIdeal ⊔ m.finite = ⊤ := by
      by_contra ht
      exact hm (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le ht le_sup_left).ge))
    change τ (g a) = g (ρ ((C.artinEquiv m).symm (restrictContained i τ)) a)
    rw [frob_restriction C m i hf hc, MulEquiv.symm_apply_apply]
    exact hs τ a _ w hp hf (hN a ⟨v.asIdeal, v.ne_bot, hc⟩ hp (hl a))
  have hs := (frobenius_generate_prime_norm_monoid K D _ (eventually_cofinite.mp hgood)).ge
    (Submonoid.mem_top σ)
  change ∀ a, σ (g a) = g (r σ a)
  induction hs using Submonoid.closure_induction_left with
  | one => rw [map_one]; exact fun _ => rfl
  | mul_left τ hτ δ _ ih =>
    obtain ⟨v, w, hv, hp, hf⟩ := hτ
    intro a
    rw [AlgEquiv.mul_apply, ih, map_mul]
    exact (not_not.mp hv) w τ hp hf (r δ a)

/-- Arithmetic Frobenius congruences outside a bounded set of prime norms
identify the Artin action on all the values, including at the omitted ideals. -/
theorem absolute_action (C : Hilbert12.ClassFieldTheory K) (m : Modulus K)
    (ρ : RayClass m →* Function.End α) (f : α → ℂ) (ha : ∀ a, IsAlgebraic ℚ (f a))
    (h : ∀ a, ∃ N : ℕ, ∀ P : PrimeTo m, P.val.absNorm.Prime → N < P.val.absNorm →
      ∀ V : ValuationSubring ℂ, Centered V P.val →
        V.valuation (f (ρ (idealClass m P) a) - (f a) ^ P.val.absNorm) < 1) :
    ∃ h : ∀ a, f a ∈ C.rayField m, ∀ (P : PrimeTo m) (a : α),
      (C.artin m P ⟨f a, h a⟩ : ℂ) = f (ρ (idealClass m P) a) := by
  have : FiniteDimensional K (C.rayField m) := (C.finiteAbelian m).1
  have : IsGalois K (C.rayField m) := (C.finiteAbelian m).2.1
  let U := adjoin K (Set.range f) ⊔ C.rayField m
  have : FiniteDimensional K (adjoin K (Set.range f)) := finiteDimensional_adjoin (by
    rintro _ ⟨a, rfl⟩
    exact (ha a).isIntegral.tower_top)
  let D := normalClosure K U ℂ
  have hn : IsNormalClosure K U D :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal K D := hn.normal
  have : NumberField D := NumberField.of_module_finite K D
  have : IsGalois K D := {}
  have i : C.rayField m ≤ D := le_sup_right.trans U.le_normalClosure
  have j : adjoin K (Set.range f) ≤ D := le_sup_left.trans U.le_normalClosure
  let g (a : α) : D := ⟨f a, j (subset_adjoin K _ ⟨a, rfl⟩)⟩
  have act := layer_action C m i ρ g h
  have hm (a : α) : f a ∈ C.rayField m := by
    let E := (C.rayField m).comap D.val
    change g a ∈ E
    rw [← IsGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro σ hσ
    have hr : restrictContained i σ = 1 := by
      refine AlgEquiv.ext fun x => Subtype.ext ?_
      rw [restrictContained_apply_coe]
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact congrArg Subtype.val (hσ (inclusion i x) x.property)
    rw [act, hr, map_one, map_one]
    rfl
  refine ⟨hm, fun P a => ?_⟩
  let : Algebra (C.rayField m) D := (inclusion i).toAlgebra
  have : IsScalarTower K (C.rayField m) D := .of_algebraMap_eq' rfl
  let σ := (C.artin m P).liftNormal D
  have hσ : restrictContained i σ = C.artinEquiv m (idealClass m P) :=
    (C.artin m P).restrict_liftNormal D
  have he := act σ a
  rw [hσ, MulEquiv.symm_apply_apply] at he
  have hc := restrictContained_apply_coe i σ ⟨f a, hm a⟩
  rw [hσ] at hc
  exact hc.trans (congrArg Subtype.val he)

#print axioms valuation_eq_one_of_large_prime
#print axioms absolute_action

end TorsionFields.Combined
