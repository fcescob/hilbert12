import Research.Geometry.CMCertificate
import Research.Geometry.CMFrobDivisor

/-! Archimedean rigidity of balanced witnesses and finiteness of the
integral scalars satisfying a fixed certificate. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField
open scoped Classical nonZeroDivisors

variable {E : Type} [Field E] [NumberField E] {h g p : ℕ} {d b : 𝓞 E}
  {a a' u v : Eˣ} {x : FiniteIdeleGroup E}

/-- The product formula forces every individual upper bound to be sharp. -/
theorem norm_eq_of_frob_bound (hd : d ≠ 0) (hdeg : Module.finrank ℚ E = 2 * g)
    (hN : Ideal.absNorm (Ideal.span {d}) = (p ^ g) ^ h)
    (harch : ∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h) (i : Emb E) :
    ‖i (d : E)‖ = Real.sqrt p ^ h := by
  have he : (∏ τ : Emb E, ‖τ (d : E)‖) = ∏ _τ : Emb E, Real.sqrt p ^ h := by
    rw [← absNorm_span_eq_prod_embeddings, hN, Finset.prod_const, Finset.card_univ,
      AlgHom.card, hdeg, ← pow_mul (Real.sqrt p),
      show h * (2 * g) = 2 * (g * h) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
      pow_mul, Nat.cast_pow, Nat.cast_pow]
  refine (harch i).eq_or_lt.resolve_right fun hlt => he.not_lt ?_
  exact Finset.prod_lt_prod₀ (fun τ _ => norm_pos_iff.mpr ((map_ne_zero τ).mpr (toUnit d hd).ne_zero))
    (fun τ _ => harch τ) ⟨i,Finset.mem_univ _,hlt⟩

theorem balanced_of_frob_bound (hd : d ≠ 0) (hdeg : Module.finrank ℚ E = 2 * g)
    (hN : Ideal.absNorm (Ideal.span {d}) = (p ^ g) ^ h)
    (harch : ∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h) : Balanced (toUnit d hd) :=
  fun i j => (norm_eq_of_frob_bound hd hdeg hN harch i).trans
    (norm_eq_of_frob_bound hd hdeg hN harch j).symm

private lemma exists_integer_of_principal_le_one (hu : (toPrincipalIdeal (𝓞 E) E u).val ≤ 1) :
    ∃ z : 𝓞 E, (z : E) = u.val := by
  rw [coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_le_iff_mem,
    FractionalIdeal.mem_one_iff] at hu
  exact hu

/-- The integral divisor implies integrality of the return witness. Taking a
positive root preserves integrality over `ℤ`. -/
theorem Certificate.exists_integer (ha : Certificate h b x a) (hh : 0 < h) (hx : Integral x) :
    ∃ z : 𝓞 E, (z : E) = a.val := by
  obtain ⟨u,he,hu,-⟩ := ha
  have hu' : (toPrincipalIdeal (𝓞 E) E u).val ≤ 1 := by
    rw [hu, ← map_pow]
    exact integral_iff_fractionalIdeal_le_one.mp (hx.pow h)
  obtain ⟨z,hz⟩ := exists_integer_of_principal_le_one hu'
  have hi : IsIntegral ℤ a.val := by
    apply IsIntegral.of_pow hh
    rw [he, ← hz]
    exact b.isIntegral_coe.mul z.isIntegral_coe
  exact ⟨⟨a.val,hi⟩,rfl⟩

theorem Certificate.exists_toUnit (ha : Certificate h b x a) (hh : 0 < h) (hx : Integral x) :
    ∃ (z : 𝓞 E) (hz : z ≠ 0), toUnit z hz = a := by
  obtain ⟨z,hz⟩ := ha.exists_integer hh hx
  have hn : z ≠ 0 := fun h0 => a.ne_zero (by rw [← hz, h0]; rfl)
  exact ⟨z,hn,Units.ext hz⟩

/-- A balanced global unit has modulus one at every embedding. -/
theorem Balanced.norm_eq_one (hu : Balanced u) (hp : toPrincipalIdeal (𝓞 E) E u = 1)
    (i : Emb E) : ‖i u.val‖ = 1 := by
  obtain ⟨z,hz⟩ := exists_integer_of_principal_le_one (u := u) (by rw [hp, Units.val_one])
  have hI : Ideal.span {z} = ⊤ := by
    apply FractionalIdeal.coeIdeal_injective (K := E)
    dsimp only
    change algebraMap (𝓞 E) E z = u.val at hz
    rw [FractionalIdeal.coeIdeal_span_singleton, hz, ← coe_toPrincipalIdeal, hp,
      Units.val_one, FractionalIdeal.coeIdeal_top]
  have he := absNorm_span_eq_prod_embeddings z
  simp only [hI, Ideal.absNorm_top, Nat.cast_one, hz, fun τ => hu τ i, Finset.prod_const,
    Finset.card_univ, AlgHom.card] at he
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Module.finrank_pos (R := ℚ) (M := E)).ne').mp
    (he.symm.trans (one_pow _).symm)

/-- The divisor determines all archimedean sizes of a balanced scalar. -/
theorem Balanced.norm_eq_of_principal_eq (hu : Balanced u) (hv : Balanced v)
    (he : toPrincipalIdeal (𝓞 E) E u = toPrincipalIdeal (𝓞 E) E v) (i : Emb E) :
    ‖i u.val‖ = ‖i v.val‖ := by
  have h := (hu.div hv).norm_eq_one (by rw [map_div, he, div_self']) i
  rwa [Units.val_div_eq_div_val, map_div₀, norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr ((map_ne_zero i).mpr v.ne_zero))] at h

/-- A fixed certificate determines the archimedean sizes even before
assuming that the input idèle is integral. -/
theorem Certificate.norm_eq (ha : Certificate h b x a) (ha' : Certificate h b x a')
    (hh : 0 < h) (i : Emb E) : ‖i a.val‖ = ‖i a'.val‖ := by
  obtain ⟨u,he,hI,hu⟩ := ha
  obtain ⟨v,he',hI',hv⟩ := ha'
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hh.ne').mp
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, he, he', map_mul, map_mul,
    norm_mul, norm_mul, hu.norm_eq_of_principal_eq hv (hI.trans hI'.symm) i]

/-- For fixed data all integral solutions lie in the same bounded box.
Neither nonvanishing of the correction nor integrality of `x` is needed. -/
theorem finite_certificates (hh : 0 < h) (b : 𝓞 E) (x : FiniteIdeleGroup E) :
    {z : 𝓞 E | ∃ hz : z ≠ 0, Certificate h b x (toUnit z hz)}.Finite := by
  let S := {z : 𝓞 E | ∃ hz : z ≠ 0, Certificate h b x (toUnit z hz)}
  change S.Finite
  rcases Set.eq_empty_or_nonempty S with hs | ⟨z,hz,hc⟩
  · rw [hs]
    exact Set.finite_empty
  refine (finite_bounded_integers E (∑ i : Emb E, ‖i (z : E)‖)).subset ?_
  rintro y ⟨hy,hcy⟩ i
  exact (hcy.norm_eq hc hh i).le.trans
    (Finset.single_le_sum (f := fun j : Emb E => ‖j (z : E)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

#print axioms balanced_of_frob_bound
#print axioms Certificate.exists_integer
#print axioms Certificate.exists_toUnit
#print axioms Certificate.norm_eq
#print axioms finite_certificates
end TorsionFields.Geometry.CMModel
