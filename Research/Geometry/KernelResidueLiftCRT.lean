import Research.Geometry.Base
import Research.Geometry.ConductorPower

/-! Lift a single nonzero residue to a totally positive algebraic integer,
then evaluate products of its conjugates using the decomposition group. -/
noncomputable section
namespace TorsionFields.Geometry.KernelResidue
open NumberField IsDedekindDomain ConductorPower
open scoped Classical Pointwise

variable {F : Type} [Field F] [NumberField F] {v : Place ℚ} {m : ℕ}

private lemma nat_mem_above {T : Place F} (hT : finitePlaceBelow (K := ℚ) T = v) (r : ℕ) :
    (r : 𝓞 F) ∈ T.asIdeal ↔ (r : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← hT, finitePlaceBelow_asIdeal, Ideal.mem_under, map_natCast]

private lemma separate_residue (W : Place F) (hW : finitePlaceBelow (K := ℚ) W = v)
    (r : 𝓞 F) : ∃ b : 𝓞 F, Ideal.Quotient.mk W.asIdeal b = Ideal.Quotient.mk W.asIdeal r ∧
      ∀ T : Place F, finitePlaceBelow (K := ℚ) T = v → T ≠ W → Ideal.Quotient.mk T.asIdeal b = 0 := by
  let S := {T : Place F | finitePlaceBelow (K := ℚ) T = v}
  let : Finite S := (finite_finitePlaceBelow_fibre (L := F) v).to_subtype
  let I (T : S) := T.val.asIdeal
  have hI : Pairwise (Function.onFun IsCoprime I) := fun T U h =>
    T.val.isCoprime_of_ne U.val (mt Subtype.ext h)
  obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hI
    (fun T => Ideal.Quotient.mk (I T) (if T.val = W then r else 0))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hb (T : S) : Ideal.Quotient.mk (I T) b =
      Ideal.Quotient.mk (I T) (if T.val = W then r else 0) := congrFun hy T
  refine ⟨b, ?_, fun T hT hn => ?_⟩
  · simpa only [I, ite_true] using hb ⟨W, hW⟩
  · simpa only [I, ite_eq_right hn, map_zero] using hb ⟨T, hT⟩

/-- The extra term `(t²+1)mp` makes every real embedding positive without
changing the prescribed congruences, including the full auxiliary modulus. -/
theorem exists_positive_residue (W : Place F) (hW : finitePlaceBelow (K := ℚ) W = v)
    (g : (𝓞 F ⧸ W.asIdeal)ˣ) (hm : m ≠ 0) (hmv : (m : 𝓞 ℚ) ∉ v.asIdeal) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ (∀ τ : F →+* ℝ, 0 < τ (a : F)) ∧ Ideal.Quotient.mk W.asIdeal a = g.val ∧
      (∀ σ : Gal(F/ℚ), σ • W.asIdeal ≠ W.asIdeal → Ideal.Quotient.mk W.asIdeal (σ • a) = 1) ∧
      (m : 𝓞 F) ∣ a - 1 := by
  let : Field (𝓞 F ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  have hmW : (m : 𝓞 F ⧸ W.asIdeal) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk W.asIdeal), Ne, Ideal.Quotient.eq_zero_iff_mem,
      nat_mem_above hW]
    exact hmv
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((g.val - 1) / (m : 𝓞 F ⧸ W.asIdeal))
  obtain ⟨b, hb, hb'⟩ := separate_residue W hW r
  let p := residueChar v
  let t := 1 + (m : 𝓞 F) * b
  let c := (t ^ 2 + 1) * ((m * p : ℕ) : 𝓞 F)
  have hc (T : Place F) (hT : finitePlaceBelow (K := ℚ) T = v) : Ideal.Quotient.mk T.asIdeal c = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold c
    rw [Nat.cast_mul]
    exact T.asIdeal.mul_mem_left _ (T.asIdeal.mul_mem_left _
      ((nat_mem_above hT p).mpr (residueChar_mem v)))
  have hw : Ideal.Quotient.mk W.asIdeal (t + c) = g.val := by
    rw [map_add, hc W hW, add_zero]
    unfold t
    rw [map_add, map_one, map_mul, map_natCast, hb, hr, mul_div_cancel₀ _ hmW, add_sub_cancel]
  refine ⟨t + c, fun he => g.ne_zero (by rw [← hw, he, map_zero]), fun τ => ?_, hw, ?_, ?_⟩
  · have hn : 1 ≤ ((m * p : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ m * p from Nat.mul_pos (Nat.pos_of_ne_zero hm) (residueChar_prime v).pos)
    let y := τ (algebraMap (𝓞 F) F t)
    have he := mul_nonneg (show 0 ≤ y ^ 2 + 1 by positivity) (sub_nonneg.mpr hn)
    simp only [c, map_add, map_mul, map_natCast, map_one, map_pow]
    change 0 < y + (y ^ 2 + 1) * ((m * p : ℕ) : ℝ)
    nlinarith [sq_nonneg (2 * y + 1)]
  · intro σ hσ
    let T := finitePlaceEquiv ℚ F σ⁻¹ W
    have he : T.asIdeal = σ⁻¹ • W.asIdeal := finitePlaceEquiv_asIdeal ℚ F σ⁻¹ W
    have hT : finitePlaceBelow (K := ℚ) T = v :=
      (finitePlaceBelow_finitePlaceEquiv σ⁻¹ W).trans hW
    have hne : T ≠ W := by
      intro h
      have hi : W.asIdeal = σ⁻¹ • W.asIdeal := (congrArg HeightOneSpectrum.asIdeal h.symm).trans he
      exact hσ ((congrArg (σ • ·) hi).trans (smul_inv_smul _ _))
    have ht : Ideal.Quotient.mk T.asIdeal (t + c) = 1 := by
      rw [map_add, hc T hT, add_zero]
      unfold t
      rw [map_add, map_mul, hb' T hT hne, mul_zero, add_zero, map_one]
    rw [← map_one (Ideal.Quotient.mk T.asIdeal), Ideal.Quotient.eq, he,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, smul_one] at ht
    exact (Ideal.Quotient.eq.mpr ht).trans (map_one _)
  · refine ⟨b + (t ^ 2 + 1) * (p : 𝓞 F), ?_⟩
    unfold c
    rw [Nat.cast_mul]
    unfold t
    ring

lemma dvd_conjugate_prod_sub_one {a : 𝓞 F} (ha : (m : 𝓞 F) ∣ a - 1) (e : Gal(F/ℚ) → ℕ) :
    (m : 𝓞 F) ∣ (∏ τ : Gal(F/ℚ), (τ • a) ^ e τ) - 1 := by
  let I := Ideal.span {(m : 𝓞 F)}
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_one]
  refine Finset.prod_eq_one fun τ _ => ?_
  have he : Ideal.Quotient.mk I (τ • a) = 1 := by
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨b, hb⟩ := ha
    refine ⟨τ • b, ?_⟩
    have hτ : τ • (m : 𝓞 F) = (m : 𝓞 F) := map_natCast (MulSemiringAction.toRingHom _ _ τ) m
    simpa only [smul_sub, smul_one, smul_mul', hτ] using congrArg (τ • ·) hb
  rw [map_pow, he, one_pow]

private lemma residue_conjugate_prod (W : Place F) {p h : ℕ} (σ : Gal(F/ℚ))
    (hf : ∀ a : 𝓞 F, Ideal.Quotient.mk W.asIdeal (σ • a) = Ideal.Quotient.mk W.asIdeal a ^ p)
    (hb : Set.BijOn (fun i : Fin h => σ ^ i.val) Set.univ {τ | τ • W.asIdeal = W.asIdeal})
    {g : (𝓞 F ⧸ W.asIdeal)ˣ} {a : 𝓞 F} (ha : Ideal.Quotient.mk W.asIdeal a = g.val)
    (hoff : ∀ τ : Gal(F/ℚ), τ • W.asIdeal ≠ W.asIdeal → Ideal.Quotient.mk W.asIdeal (τ • a) = 1)
    (e : Gal(F/ℚ) → ℕ) :
    Ideal.Quotient.mk W.asIdeal (∏ τ : Gal(F/ℚ), (τ • a) ^ e τ) =
      (∏ i : Fin h, (g ^ (p ^ i.val)) ^ e (σ ^ i.val)).val := by
  have he (k : ℕ) : Ideal.Quotient.mk W.asIdeal (σ ^ k • a) = g.val ^ (p ^ k) := by
    induction k with
    | zero => rw [pow_zero, one_smul, ha, pow_zero, pow_one]
    | succ k ih => rw [pow_succ' σ, mul_smul, hf, ih, pow_succ p, pow_mul]
  let T := Finset.univ.filter (fun τ : Gal(F/ℚ) => τ • W.asIdeal = W.asIdeal)
  rw [map_prod, Units.coe_prod]
  symm
  refine Eq.trans ?_ (Finset.prod_subset (Finset.subset_univ T) ?_)
  · refine Finset.prod_bij (fun i _ => σ ^ i.val) (fun i _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hb.mapsTo (Set.mem_univ i)⟩) (fun _ _ _ _ => hb.injOn (Set.mem_univ _)
        (Set.mem_univ _)) ?_ ?_
    · intro τ hτ
      obtain ⟨i, _, hi⟩ := hb.surjOn (Finset.mem_filter.mp hτ).2
      exact ⟨i, Finset.mem_univ _, hi⟩
    · intro i _
      rw [map_pow, he, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  · intro τ hτ hT
    have hne : τ • W.asIdeal ≠ W.asIdeal := fun heq => hT (Finset.mem_filter.mpr ⟨hτ, heq⟩)
    rw [map_pow, hoff τ hne, one_pow]

/-- Separate positive and negative exponents before reducing. Neither the
numerator nor the denominator acquires a zero factor. -/
lemma residue_conjugate_ratio (W : Place F) {p h : ℕ} (σ : Gal(F/ℚ))
    (hf : ∀ a : 𝓞 F, Ideal.Quotient.mk W.asIdeal (σ • a) = Ideal.Quotient.mk W.asIdeal a ^ p)
    (hb : Set.BijOn (fun i : Fin h => σ ^ i.val) Set.univ {τ | τ • W.asIdeal = W.asIdeal})
    {g : (𝓞 F ⧸ W.asIdeal)ˣ} {a : 𝓞 F} (ha : Ideal.Quotient.mk W.asIdeal a = g.val)
    (hoff : ∀ τ : Gal(F/ℚ), τ • W.asIdeal ≠ W.asIdeal → Ideal.Quotient.mk W.asIdeal (τ • a) = 1)
    (d : Gal(F/ℚ) → ℤ) {z : (𝓞 F ⧸ W.asIdeal)ˣ}
    (hz : ∏ i : Fin h, (g ^ (p ^ i.val)) ^ d (σ ^ i.val) = z) :
    Ideal.Quotient.mk W.asIdeal (∏ τ : Gal(F/ℚ), (τ • a) ^ (-d τ).toNat) ≠ 0 ∧
    Ideal.Quotient.mk W.asIdeal (∏ τ : Gal(F/ℚ), (τ • a) ^ (d τ).toNat) =
      z.val * Ideal.Quotient.mk W.asIdeal (∏ τ : Gal(F/ℚ), (τ • a) ^ (-d τ).toNat) := by
  rw [residue_conjugate_prod W σ hf hb ha hoff (fun τ => (-d τ).toNat),
    residue_conjugate_prod W σ hf hb ha hoff (fun τ => (d τ).toNat)]
  refine ⟨Units.ne_zero _, ?_⟩
  rw [← Units.val_mul, ← hz, ← Finset.prod_mul_distrib]
  apply congrArg Units.val
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast (g ^ (p ^ i.val)), ← zpow_natCast (g ^ (p ^ i.val)), ← zpow_add,
    ← eq_add_of_sub_eq (Int.toNat_sub_toNat_neg (d (σ ^ i.val)))]

#print axioms exists_positive_residue
#print axioms dvd_conjugate_prod_sub_one
#print axioms residue_conjugate_ratio
end TorsionFields.Geometry.KernelResidue
