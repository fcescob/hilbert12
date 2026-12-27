import Universal.Harmonic

noncomputable section
namespace TorsionFields.Fourier
open IntermediateField Module Filter Finset
open scoped Classical

private lemma primitive_rational (n : ℕ) [NeZero n] (f : ℂ → ℂ)
    (ha : ∀ q : ℂ, IsIntegral ℚ q → IsIntegral ℚ (f q))
    (hf : ∀ (σ : Gal(ℂ/ℚ)) (q : ℂ), σ (f q) = f (σ q)) :
    ∃ r : ℚ, (r:ℂ) = (∑ u : (ZMod n)ˣ, f (principal n ^ u.val.val)) /
      (Fintype.card (ZMod n)ˣ:ℂ) := by
  have hz : IsIntegral ℚ (principal n) := IsIntegral.of_pow (NeZero.pos n)
    (by rw [(principal_primitive n).pow_eq_one]; exact isIntegral_one)
  apply rational_fixed
  · rw [div_eq_mul_inv]
    exact ((IsIntegral.sum _ fun _ _ => ha _ (hz.pow _)).mul (isIntegral_natCast _).inv).isAlgebraic
  intro σ
  rw [map_div₀,map_sum,map_natCast]
  refine congrArg (· / (Fintype.card (ZMod n)ˣ:ℂ))
    (Fintype.sum_equiv (Equiv.mulLeft (cyc n σ.toRingEquiv)) _ _ fun u => ?_)
  rw [hf]
  exact congrArg f (cyc_pow σ.toRingEquiv (principal_primitive n).pow_eq_one u.val)

lemma rational_primitiveConstant (n : ℕ) [NeZero n] : ∃ r : ℚ, (r:ℂ) = primitiveConstant n := by
  rw [primitiveConstant_eq]
  have h2 : IsIntegral ℚ (2:ℂ) := by simpa using (isIntegral_natCast (R := ℚ) (B := ℂ) 2)
  exact primitive_rational n (fun q => 2 + q) (fun _ hq => h2.add hq)
    (fun σ q => by rw [map_add,map_ofNat])

lemma rational_primitiveWeight (n : ℕ) [NeZero n] (k : ℕ) : ∃ r : ℚ, (r:ℂ) = primitiveWeight n k := by
  rw [primitiveWeight_eq]
  apply primitive_rational n (fun q => W q k) _ (fun σ q => map_W σ q k)
  exact fun _ hq => IsIntegral.prod _ fun j _ =>
    (isIntegral_one.sub (hq.pow j)).mul (isIntegral_one.sub (hq.pow j).inv)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

structure Coefficients (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) : Prop where
  finiteMean : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]
    (ψ : Gal(L/K) →* ℂ) (z : KAb K), resolvent (inflate ψ) z = coeff (projected L z) ψ
  early : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) [NeZero n], (∀ ψ : Gal(L/K) →* ℂ, ∃ k, 2 ≤ k ∧ k ≤ n ∧
      Occurs x k (fun σ => ψ (σ.restrictNormal L))) → TraceConclusion L (primitiveMean (algebraMap K ℂ x) n)
  spectrum : ∀ (χ : Gal(KAb K/K) →* ℂ), Continuous χ → ∀ k, 2 ≤ k →
    resolvent χ ⟨_,block_mem hx k⟩ = blockCoefficient x (lift χ) k ∧
    (blockCoefficient x (lift χ) k ≠ 0 ↔ Occurs x k (lift χ)) ∧
    (blockCoefficient x (lift χ) k ≠ 0 →
      1 / (2 * ((k:ℝ) * Fintype.card (Block k))^k) ≤ l (blockCoefficient x (lift χ) k))
  support : ∀ (χ : Gal(KAb K/K) →* ℂ), Continuous χ →
    (D x ≤ χ.ker ↔ ∀ᶠ k in atTop, Occurs x k (lift χ)) ∧
    (¬ D x ≤ χ.ker → ∀ k, ¬ Occurs x k (lift χ))
  gauss : ∀ (χ : Gal(KAb K/K) →* ℂ), Continuous χ → ∀ n [NeZero n] (q : KAb K),
    IsPrimitiveRoot (q:ℂ) n → ∀ h : ℤ,
      ‖moment χ q h‖ ≤ (finrank ℚ K:ℝ) * Real.sqrt (n * (Nat.gcd n h.natAbs : ℝ)) / n.totient
  diagonal : ∀ (χ : Gal(KAb K/K) →* ℂ), Continuous χ → Summable (diagonal x (lift χ)) ∧
    (D x ≤ χ.ker → 0 < l (asymptoticConstant x (lift χ)))
  error : ∀ (χ : Gal(KAb K/K) →* ℂ), Continuous χ → ∀ n [NeZero n] (q : ℂ),
    IsPrimitiveRoot q n → ∀ hz : F (algebraMap K ℂ x) q ∈ KAb K,
      ‖resolvent χ ⟨_,hz⟩ - asymptoticConstant x (lift χ)‖ ≤
        (finrank ℚ K:ℝ) * Real.sqrt n / n.totient * (1 + ∑' k, cost k) ∧
      (finrank ℚ K:ℝ) * Real.sqrt n / n.totient * (1 + ∑' k, cost k) <
        2 * finrank ℚ K * Real.sqrt n / n.totient

theorem coefficients (hgen : ℚ⟮x⟯ = ⊤) (hx : ‖algebraMap K ℂ x‖ < 1) :
    Coefficients x hx where
  finiteMean := fun _ _ _ => resolvent_trace
  early := fun _ _ _ _ _ => mean_of_occurrences hx
  spectrum χ hχ k hk := by
    have he := block_ne_zero_iff (lift χ) hx hk
    exact ⟨resolvent_block hx χ hχ hk,he,fun hm => block_lower (lift χ) hx hk (he.mp hm)⟩
  support χ hχ := exact_eventual_support hgen hx χ hχ
  gauss := fun χ hχ _ _ => mixed_moment χ hχ
  diagonal χ hχ := ⟨summable_diagonal (lift χ) hx,positive_limit hx χ hχ hgen⟩
  error := fun χ hχ _ _ _ => resolvent_error χ hχ hx

end TorsionFields.Fourier
