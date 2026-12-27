import Research.Geometry.SplitValuationsPlaces
import Research.Geometry.Terminal

/-! Read weights of a powered ideal character at completely split primes.
The signed narrow power removes the ideal class without imposing any
restriction on the numerator. The denominator is cancelled only after
proving that it divides every entry. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IsDedekindDomain DivisionPoints.RayGroup Filter
open scoped Classical Pointwise nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]

namespace SplitValuations

/-- A fixed power works simultaneously for every ideal, with a generator
having the signs prescribed at all real places. -/
theorem narrow_power (a : Id K) : ∃ α : Kˣ, RayCongruentOne (narrowModulus K) α.val ∧
    PrincipalRatio (a ^ narrowExponent K) 1 α := by
  let I : PrimeTo (narrowModulus K) :=
    ⟨a.val, mem_nonZeroDivisors_iff_ne_zero.mp a.property, sup_top_eq _⟩
  have he : idealClass _ (I ^ narrowExponent K) = idealClass (narrowModulus K) 1 := by
    rw [map_pow, map_one]
    exact Monoid.pow_exponent_eq_one _
  obtain ⟨x, hx, hI⟩ := (idealClass_eq_iff _ _).mp he
  refine ⟨Units.mk0 x (rayCongruentOne_ne_zero hx), hx, (principalRatio_iff _ _ _).mpr ?_⟩
  rw [show (I ^ narrowExponent K).val = I.val ^ narrowExponent K from
    map_pow (PrimeTo (narrowModulus K)).subtype I _] at hI
  rw [show (a ^ narrowExponent K).val = a.val ^ narrowExponent K from map_pow (Id K).subtype a _]
  exact hI

lemma ord_pow (W : Place D) (x : Dˣ) (m : ℕ) : ord W (x ^ m) = m * ord W x := by
  rw [ord_eq_iff, Units.val_pow_eq_pow_val, map_pow, valuation_eq, ← WithZero.exp_nsmul,
    nsmul_eq_mul, mul_neg]

lemma ord_power_generator (w : Place K) {a : Id K} {m : ℕ} {α : Kˣ}
    (hr : PrincipalRatio (a ^ m) 1 α) :
    ord w α = m * FractionalIdeal.count K w (a.val : Fractional K) := by
  rw [principalRatio_iff, OneMemClass.coe_one, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top,
    mul_one, show (a ^ m).val = a.val ^ m from map_pow (Id K).subtype a m,
    FractionalIdeal.coeIdeal_pow] at hr
  rw [ord, ← hr, FractionalIdeal.count_pow]

variable [IsGalois ℚ D] {v : Place ℚ} {W : Place D}

/-- No ramification factor appears on restriction along any embedding. -/
theorem intValuation_contract (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (σ : K →ₐ[ℚ] D) (x : 𝓞 K) :
    W.intValuation (RingOfIntegers.mapRingHom σ.toRingHom x) = (contract σ W).intValuation x := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let w := contract σ W
  have : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have he : w.asIdeal.ramificationIdx' W.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot]
    exact Nat.eq_one_of_dvd_one ((indices_eq_one hs hW).1 ▸
      Ideal.ramificationIdx_above_dvd (R := 𝓞 ℚ) w.asIdeal W.asIdeal)
  change W.intValuation (algebraMap (𝓞 K) (𝓞 D) x) = w.intValuation x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero]
  have hmap := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (I := Ideal.span {x}) (mt Ideal.span_singleton_eq_bot.mp hx) w.irreducible W.irreducible W.ne_bot
  rw [he, Nat.cast_one, one_mul, Ideal.map_span, Set.image_singleton] at hmap
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 D))).mpr hx),
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hx,
    multiplicity_eq_of_emultiplicity_eq hmap]

theorem valuation_contract (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (σ : K →ₐ[ℚ] D) (x : K) :
    W.valuation D (σ x) = (contract σ W).valuation K x := by
  have hi (a : 𝓞 K) : W.valuation D (σ (algebraMap (𝓞 K) K a)) =
      (contract σ W).valuation K (algebraMap (𝓞 K) K a) := by
    change W.valuation D (algebraMap (𝓞 D) D (RingOfIntegers.mapRingHom σ.toRingHom a)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_contract hs hW]
  obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ x
  rw [IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀, hi, hi]

lemma ord_contract (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (σ : K →ₐ[ℚ] D) (x : Kˣ) :
    ord W (Units.map σ.toMonoidHom x) = ord (contract σ W) x := by
  rw [ord_eq_iff, ← valuation_eq]
  exact valuation_contract hs hW σ x.val

lemma ord_principalWeight (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (j : Emb K → K →ₐ[ℚ] D) (n : Emb K → ℤ) (x : Kˣ) :
    ord W (principalWeight j n x) = ∑ i, n i * ord (contract (j i) W) x := by
  rw [ord_eq_iff, principalWeight_val, map_prod]
  suffices ∀ s : Finset (Emb K), (∏ i ∈ s, W.valuation D (j i x.val ^ n i)) =
      WithZero.exp (-(∑ i ∈ s, n i * ord (contract (j i) W) x)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add, WithZero.exp_add, ih,
      map_zpow₀, valuation_contract hs hW, valuation_eq, ← WithZero.exp_zsmul,
      zsmul_eq_mul, Int.cast_id, mul_neg]

/-- The integral row read at a single prime of the coefficient field. -/
def ordRow (χ : IdealCharacter K D) (j : Emb K → K →ₐ[ℚ] D) (W : Place D) (i : Emb K) : ℤ :=
  ord W (χ.value (primeId (contract (j i) W)))

variable {j : Emb K → K →ₐ[ℚ] D}

/-- The permutation on the labels induced by postcomposition with `g`. -/
def translate (hj : Function.Injective j) (g : Gal(D/ℚ)) (i : Emb K) : Emb K :=
  (Equiv.ofBijective j (emb_bijective hj)).symm (g.toAlgHom.comp (j i))

omit [IsGalois ℚ D] in
lemma translate_spec (hj : Function.Injective j) (g : Gal(D/ℚ)) (i : Emb K) :
    j (translate hj g i) = g.toAlgHom.comp (j i) :=
  (Equiv.ofBijective j (emb_bijective hj)).apply_symm_apply _

omit [IsGalois ℚ D] in
lemma contract_translate (hj : Function.Injective j) (g : Gal(D/ℚ)) (i : Emb K) (W : Place D) :
    contract (j (translate hj g i)) (finitePlaceEquiv ℚ D g W) = contract (j i) W := by
  rw [translate_spec hj, contract_comp, ← finitePlaceEquiv_mul, inv_mul_cancel, finitePlaceEquiv_one]

/-- Restriction of a complex automorphism using the chosen embedding of `D`. -/
def restrictAut (ι : Emb D) (g : Aut) : Gal(D/ℚ) :=
  letI : Algebra D ℂ := ι.toRingHom.toAlgebra
  g.restrictNormal D

lemma restrictAut_apply (ι : Emb D) (g : Aut) (x : D) : ι (restrictAut ι g x) = g (ι x) := by
  let : Algebra D ℂ := ι.toRingHom.toAlgebra
  exact g.restrictNormal_commutes D x

lemma translate_restrictAut (hj : Function.Injective j) (ι : Emb D) (hι : ∀ i, ι.comp (j i) = i)
    (g : Aut) (i : Emb K) : translate hj (restrictAut ι g) i = g • i := by
  apply AlgHom.ext
  intro x
  rw [← hι (translate _ _ _), AlgHom.comp_apply, translate_spec hj, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, restrictAut_apply, emb_smul_apply]
  exact congrArg g (DFunLike.congr_fun (hι i) x)

end SplitValuations

namespace IdealCharacter.WeightLaw
open SplitValuations
variable [IsGalois ℚ D] {v : Place ℚ} {W : Place D} {χ : IdealCharacter K D}
  {j : Emb K → K →ₐ[ℚ] D} {b : ℕ} {n w : Emb K → ℤ} {a c : Id K}

/-- The valuation identity for *every* ideal in the domain, whether or not
its prime factors belong individually to the domain. -/
theorem ord_formula (h : χ.WeightLaw j b n) (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (ha : a ∈ χ.domain) :
    b * ord W (χ.value a) = ∑ i, n i * FractionalIdeal.count K (contract (j i) W) a.val := by
  obtain ⟨α, -, hr⟩ := narrow_power a
  have he := h _ (χ.domain.pow_mem ha _) _ χ.domain.one_mem α hr
  rw [χ.one, div_one, χ.pow ha] at he
  have ho := congrArg (ord W) he
  rw [ord_pow, ord_pow, ord_principalWeight hs hW] at ho
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (narrowExponent_pos K).ne')
  rw [mul_left_comm, ho, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ord_power_generator _ hr, mul_left_comm]

/-- The numerator is an actual multiple of the denominator, prime by prime. -/
theorem numerator_eq_ord (h : χ.WeightLaw j b n) (hj : Function.Injective j)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v)
    (i : Emb K) (hi : primeId (contract (j i) W) ∈ χ.domain) :
    n i = b * ord W (χ.value (primeId (contract (j i) W))) := by
  rw [h.ord_formula hs hW hi, Fintype.sum_eq_single i]
  · change n i = n i * FractionalIdeal.count K (contract (j i) W) (contract (j i) W).asIdeal
    rw [FractionalIdeal.count_self, mul_one]
  · intro l hl
    have hne : contract (j i) W ≠ contract (j l) W :=
      fun he => hl (hj (contract_injective hs hW he)).symm
    exact (congrArg (n l * ·) (FractionalIdeal.count_maximal_coprime K _ hne)).trans (mul_zero _)

/-- In the original law, conjugating the observing place acts on the
numerator index by postcomposition, with the return prime unchanged. -/
theorem numerator_conjugate (h : χ.WeightLaw j b n) (hj : Function.Injective j)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v)
    (i : Emb K) (hi : primeId (contract (j i) W) ∈ χ.domain) (g : Gal(D/ℚ)) :
    n (translate hj g i) =
      b * ord (finitePlaceEquiv ℚ D g W) (χ.value (primeId (contract (j i) W))) := by
  rw [← contract_translate hj g i W] at hi ⊢
  exact h.numerator_eq_ord hj hs ((finitePlaceBelow_finitePlaceEquiv g W).trans hW) _ hi

theorem integral (h : χ.WeightLaw j b n) (hj : Function.Injective j)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v)
    (hm : ∀ i, primeId (contract (j i) W) ∈ χ.domain) : n = (b : ℤ) • ordRow χ j W :=
  funext fun i => h.numerator_eq_ord hj hs hW i (hm i)

/-- Cofinite return of primes suffices to obtain the integral weight law. -/
theorem exists_integral (h : χ.WeightLaw j b n) (hj : Function.Injective j)
    (hm : ∀ᶠ s in cofinite, primeId s ∈ χ.domain) :
    ∃ w : Emb K → ℤ, n = (b : ℤ) • w ∧ χ.WeightLaw j b ((b : ℤ) • w) := by
  let S := eventually_cofinite.mp hm
  obtain ⟨p, -, hs, ⟨W, hW⟩, hK, -⟩ := exists_split ∅ S.toFinset (∅ : Finset (Place D))
  have hem : ∀ i, primeId (contract (j i) W) ∈ χ.domain := by
    intro i
    by_contra he
    exact hK _ ((below_contract _ _).trans hW) (S.mem_toFinset.mpr he)
  have hw := h.integral hj hs hW hem
  exact ⟨_, hw, hw ▸ h⟩

omit [IsGalois ℚ D] in
theorem integral_ratio (h : χ.WeightLaw j b ((b : ℤ) • w)) {α : Kˣ}
    (ha : a ∈ χ.domain) (hc : c ∈ χ.domain) (hr : PrincipalRatio a c α) :
    (χ.value a / χ.value c) ^ b = principalWeight j w α ^ b :=
  h.of_integral (fun _ => rfl) ha hc hr

omit [IsGalois ℚ D] in
theorem integral_units (h : χ.WeightLaw j b ((b : ℤ) • w)) (ε : (𝓞 K)ˣ) :
    principalWeight j w (RayClass.integralUnitToFieldUnit ε) ^ b = 1 := by
  rw [← principalWeight_zsmul, h.units]

theorem ord_formula_integral (h : χ.WeightLaw j b ((b : ℤ) • w)) (hb : 0 < b)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v)
    (ha : a ∈ χ.domain) :
    ord W (χ.value a) = ∑ i, w i * FractionalIdeal.count K (contract (j i) W) a.val := by
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hb.ne')
  rw [h.ord_formula hs hW ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem ord_eq_weight (h : χ.WeightLaw j b ((b : ℤ) • w)) (hb : 0 < b)
    (hj : Function.Injective j) (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (i : Emb K)
    (hi : primeId (contract (j i) W) ∈ χ.domain) :
    ord W (χ.value (primeId (contract (j i) W))) = w i :=
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr hb.ne') (h.numerator_eq_ord hj hs hW i hi).symm

/-- Keep the prime of `K` fixed and conjugate the observing place of `D`. -/
theorem ord_conjugate (h : χ.WeightLaw j b ((b : ℤ) • w)) (hb : 0 < b)
    (hj : Function.Injective j) (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (i : Emb K)
    (hi : primeId (contract (j i) W) ∈ χ.domain) (g : Gal(D/ℚ)) :
    ord (finitePlaceEquiv ℚ D g W) (χ.value (primeId (contract (j i) W))) = w (translate hj g i) :=
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr hb.ne') (h.numerator_conjugate hj hs hW i hi g).symm

/-- With compatible complex labels the index is exactly `g • i`. -/
theorem ord_smul (h : χ.WeightLaw j b ((b : ℤ) • w)) (hb : 0 < b)
    (ι : Emb D) (hι : ∀ i, ι.comp (j i) = i) (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) (i : Emb K)
    (hi : primeId (contract (j i) W) ∈ χ.domain) (g : Aut) :
    ord (finitePlaceEquiv ℚ D (restrictAut ι g) W) (χ.value (primeId (contract (j i) W))) =
      w (g • i) := by
  have hj : Function.Injective j := Function.LeftInverse.injective (g := fun σ => ι.comp σ) hι
  rw [h.ord_conjugate hb hj hs hW i hi, translate_restrictAut hj ι hι]

#print axioms ord_formula
#print axioms numerator_eq_ord
#print axioms numerator_conjugate
#print axioms integral
#print axioms exists_integral
#print axioms integral_ratio
#print axioms integral_units
#print axioms ord_formula_integral
#print axioms ord_eq_weight
#print axioms ord_conjugate
#print axioms ord_smul
end IdealCharacter.WeightLaw
end TorsionFields.Geometry
