import Research.Geometry.KernelResidueLiftCRT
import Research.Geometry.KernelResidueFrob
import Research.Geometry.KernelResidueWeights
import Research.Geometry.KernelResidueProduct

/-! Simultaneous unpowered residue lifting in the common kernel of all row
characters. Only primes ramifying in the normal closure have to be excluded. -/
noncomputable section
namespace TorsionFields.Geometry.KernelResidue
open NumberField Filter ConductorPower TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable (K : Type) [Field K] [NumberField K]

/-- The selected embedding into the normal closure, restricted to integers. -/
abbrev jInt (i : Emb K) : 𝓞 K →+* 𝓞 (D K) := RingOfIntegers.mapRingHom (j K i).toRingHom

lemma jInt_apply (i : Emb K) (x : 𝓞 K) : (jInt K i x : D K) = j K i (x : K) := rfl

lemma jInt_act (σ : Gal(D K/ℚ)) (i : Emb K) (x : 𝓞 K) :
    jInt K (act K σ i) x = σ • jInt K i x :=
  RingOfIntegers.ext (j_act_apply K σ i x)

lemma jInt_product (w : Emb K → ℤ) (a : 𝓞 (D K)) (i : Emb K) :
    jInt K i (product w a) = ∏ τ : Gal(D K/ℚ), (τ • a) ^ (w (act K τ⁻¹ i)).toNat := by
  apply RingOfIntegers.ext
  rw [jInt_apply, RingOfIntegers.coe_eq_algebraMap (K := D K), map_prod, j_product]
  simp only [map_pow]
  rfl

/-- For every auxiliary modulus away from `v`, lift the residue tuple to a
positive principal element in the exact character kernel. The integral
numerator and denominator are separately congruent to one at that modulus. -/
theorem eventually_exists_lift :
    ∀ᶠ v : Place ℚ in cofinite, ∀ W : Place (D K), finitePlaceBelow (K := ℚ) W = v →
      ∀ (x : 𝓞 K) (z : Emb K → (𝓞 (D K) ⧸ W.asIdeal)ˣ),
      (∀ i, Ideal.Quotient.mk W.asIdeal (jInt K i x) = (z i).val) →
      (∀ B ∈ allRows K, ∏ i ∈ Finset.univ.filter (· ∈ B), z i = 1) →
      ∀ m : ℕ, m ≠ 0 → (m : 𝓞 ℚ) ∉ v.asIdeal →
      ∃ (α : Kˣ) (b c : 𝓞 K), b ≠ 0 ∧ c ≠ 0 ∧ α.val = (b : K) / (c : K) ∧
        (∀ τ : K →+* ℝ, 0 < τ (α : K)) ∧
        (∀ n ∈ rowLattice (allRows K), character (fun i : Emb K => Units.map i.toMonoidHom α) n = 1) ∧
        (∀ i, Ideal.Quotient.mk W.asIdeal (jInt K i c) ≠ 0 ∧
          Ideal.Quotient.mk W.asIdeal (jInt K i b) = (z i).val * Ideal.Quotient.mk W.asIdeal (jInt K i c)) ∧
        ∀ i, (m : 𝓞 (D K)) ∣ (jInt K i b - 1) ∧ (m : 𝓞 (D K)) ∣ (jInt K i c - 1) := by
  filter_upwards [eventually_kernelResidueFrob (D K)] with v hv
  intro W hW x z hx hB
  obtain ⟨h, σ, _, hcard, hσ, hf, hb⟩ := hv W hW
  let : Field (𝓞 (D K) ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  let := Fintype.ofFinite (𝓞 (D K) ⧸ W.asIdeal)
  rw [Nat.card_eq_fintype_card] at hcard
  have hz (i : Emb K) : z (act K σ i) = z i ^ residueChar v := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hx, ← hx, jInt_act, hf]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 (D K) ⧸ W.asIdeal)ˣ)
  obtain ⟨w, hw, hprod⟩ := exists_weights K hcard σ hσ z hz hB g hg
  intro m hm hmv
  obtain ⟨a, ha, hpos, haW, hoff, ham⟩ := exists_positive_residue W hW g hm hmv
  refine ⟨ratio w ha, product w a, product (-w) a, product_ne_zero w ha, product_ne_zero (-w) ha,
    ratio_val w ha, fun τ => ?_, product_kernel hw ha, fun i => ?_, fun i => ?_⟩
  · rw [ratio_val, map_div₀]
    exact div_pos (product_pos w ha hpos τ) (product_pos (-w) ha hpos τ)
  · rw [jInt_product, jInt_product]
    exact residue_conjugate_ratio W σ hf hb haW hoff (fun τ => w (act K τ⁻¹ i)) (hprod i)
  · rw [jInt_product, jInt_product]
    exact ⟨dvd_conjugate_prod_sub_one ham _, dvd_conjugate_prod_sub_one ham _⟩

#print axioms jInt_product
#print axioms eventually_exists_lift
end TorsionFields.Geometry.KernelResidue
