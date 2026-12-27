import Universal.LocalFrobeniusBasic
import Universal.Automorphisms

noncomputable section
open NumberField IsDedekindDomain
open Polynomial (cyclotomic)
open scoped Classical
namespace TorsionFields.LocalFrobenius

attribute [local instance] Ideal.Quotient.field

section Reduction

variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

/-- The reduction map at an actual number-field prime, including elements with
prime-to-`P` denominators. -/
def reduction : P.valuationSubringAtPrime E →+* (𝓞 E ⧸ P.asIdeal) :=
  IsLocalization.lift (M := P.asIdeal.primeCompl) (g := Ideal.Quotient.mk P.asIdeal)
    (fun d => isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp d.property))

lemma reduction_int (n : 𝓞 E) :
    reduction P (algebraMap (𝓞 E) (P.valuationSubringAtPrime E) n) =
      Ideal.Quotient.mk P.asIdeal n :=
  IsLocalization.lift_eq _ _

/-- View an element integral at `P` in the local ring. -/
def localize (y : E) (hy : P.valuation E y ≤ 1) : P.valuationSubringAtPrime E :=
  ⟨y, by rw [P.valuationSubringAtPrime_eq_valuationSubring]; exact hy⟩

lemma reduction_fraction {y : E} (hy : P.valuation E y ≤ 1) {n d : 𝓞 E}
    (hd : d ∉ P.asIdeal) (h : y * (d : E) = n) :
    reduction P (localize P y hy) = Ideal.Quotient.mk P.asIdeal n / Ideal.Quotient.mk P.asIdeal d := by
  have hd' : Ideal.Quotient.mk P.asIdeal d ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hd
  rw [eq_div_iff hd', ← reduction_int P d, ← map_mul, ← reduction_int P n]
  exact congrArg (reduction P) (Subtype.ext h)

lemma reduction_ne {y : P.valuationSubringAtPrime E} (hy : P.valuation E y = 1) :
    reduction P y ≠ 0 := by
  let z := localize P (y : E)⁻¹ (by rw [map_inv₀, hy, inv_one])
  have he : y * z = 1 := by
    have hn : (y : E) ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
    exact Subtype.ext (mul_inv_cancel₀ hn)
  exact (IsUnit.of_mul_eq_one _ (show reduction P y * reduction P z = 1 by
    rw [← map_mul, he, map_one])).ne_zero

/-- Extend the ordinary Frobenius congruence on integers to the localization by
clearing a denominator, which need not be fixed by the lift. -/
theorem reduction_frob (τ : E →+* E) (Q : ℕ)
    (hτ : ∀ a : 𝓞 E, RingOfIntegers.mapRingHom τ a - a ^ Q ∈ P.asIdeal)
    {y z : P.valuationSubringAtPrime E} (he : (z : E) = τ y) :
    reduction P z = reduction P y ^ Q := by
  let φ := RingOfIntegers.mapRingHom τ
  have hc (a : 𝓞 E) : Ideal.Quotient.mk P.asIdeal (φ a) = Ideal.Quotient.mk P.asIdeal a ^ Q := by
    rw [← map_pow, Ideal.Quotient.eq]
    exact hτ a
  obtain ⟨⟨n,d⟩, hnd⟩ := IsLocalization.surj P.asIdeal.primeCompl y
  have hd : Ideal.Quotient.mk P.asIdeal d.val ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp d.property
  have he' : z * algebraMap (𝓞 E) (P.valuationSubringAtPrime E) (φ d) =
      algebraMap (𝓞 E) (P.valuationSubringAtPrime E) (φ n) := by
    apply Subtype.ext
    change (z : E) * τ (d.val : E) = τ (n : E)
    rw [he, ← map_mul]
    exact congrArg τ (congrArg Subtype.val hnd)
  apply mul_right_cancel₀ (pow_ne_zero Q hd)
  calc
    _ = reduction P z * Ideal.Quotient.mk P.asIdeal (φ d) := by rw [hc]
    _ = Ideal.Quotient.mk P.asIdeal n ^ Q := by
      rw [← reduction_int P (φ d), ← map_mul, he', reduction_int, hc]
    _ = _ := by
      rw [← mul_pow, ← reduction_int P d.val, ← map_mul, hnd, reduction_int]

end Reduction

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {E : IntermediateField K ℂ} [NumberField E] {k : ℕ} {p : Block k} {x : K}
  {𝔭 : HeightOneSpectrum (𝓞 K)} {𝔓 : HeightOneSpectrum (𝓞 E)} {σ : Gal(ℂ/K)}

/-- Arithmetic Frobenius on the auxiliary number field and an extension to `ℂ`. -/
structure Lift (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : HeightOneSpectrum (𝓞 E))
    (σ : Gal(ℂ/K)) where
  τ : Gal(E/K)
  extendsTo : ∀ y : E, σ (y : ℂ) = (τ y : ℂ)
  congr : ∀ a : 𝓞 E,
    RingOfIntegers.mapRingHom τ.toRingHom a - a ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓.asIdeal

variable [𝔓.asIdeal.LiesOver 𝔭.asIdeal]

/-- A lift is available for any finite Galois auxiliary field; no assumption on
ramification of the entire auxiliary field is needed. -/
theorem exists_lift [FiniteDimensional K E] [IsGalois K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔓 : HeightOneSpectrum (𝓞 E)) [𝔓.asIdeal.LiesOver 𝔭.asIdeal] :
    ∃ σ : Gal(ℂ/K), Nonempty (Lift 𝔭 𝔓 σ) := by
  have : Finite (𝓞 E ⧸ 𝔓.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔓.ne_bot
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (Gal(E/K)) 𝔓.asIdeal
  obtain ⟨σ, hσ⟩ := exists_complex_lift τ
  refine ⟨σ, ⟨⟨τ, hσ, fun a => ?_⟩⟩⟩
  have h := hτ a
  rw [← 𝔓.asIdeal.over_def 𝔭.asIdeal] at h
  exact h

namespace Lift

variable (s : Lift 𝔭 𝔓 σ)
include s
omit [NumberField E]

/-- The action of the lift on the ring of integers, as a ground-algebra map. -/
def integerAction : 𝓞 E →ₐ[𝓞 K] 𝓞 E where
  __ := RingOfIntegers.mapRingHom s.τ.toRingHom
  commutes' a := RingOfIntegers.ext (s.τ.commutes (a : K))

lemma isArithFrobAt : s.integerAction.IsArithFrobAt 𝔓.asIdeal := by
  intro a
  rw [← 𝔓.asIdeal.over_def 𝔭.asIdeal]
  exact s.congr a

/-- The torsion argument itself is raised to the norm, away from its order. -/
theorem on_torsion {n : ℕ} {q : ℂ} (hq : q ^ n = 1) (hqE : q ∈ E)
    (hn : (n : 𝓞 K) ∉ 𝔭.asIdeal) : σ q = q ^ Ideal.absNorm 𝔭.asIdeal := by
  have hnE : (n : 𝓞 E) ∉ 𝔓.asIdeal := by
    simpa only [map_natCast] using mt (𝔓.asIdeal.mem_of_liesOver 𝔭.asIdeal (n : 𝓞 K)).mpr hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]; exact zero_mem _))
  let u : E := ⟨q, hqE⟩
  have hu : u ^ n = 1 := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hq)
  let z : 𝓞 E := ⟨u, IsIntegral.of_pow hn0 (by rw [hu]; exact isIntegral_one)⟩
  have hz : z ^ n = 1 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_one]
    exact hu
  have h := s.isArithFrobAt.apply_of_pow_eq_one hz hnE
  rw [← 𝔓.asIdeal.over_def 𝔭.asIdeal] at h
  have he : s.τ u = u ^ Ideal.absNorm 𝔭.asIdeal := by
    have ht := congrArg (algebraMap (𝓞 E) E) h
    rw [map_pow] at ht
    exact ht
  exact (s.extendsTo u).trans ((congrArg E.val he).trans (map_pow E.val _ _))

/-- The sign factor of §7.1, at primes away from the order of `i`. -/
theorem sign (hi : Complex.I ∈ E) (h4 : (4 : 𝓞 K) ∉ 𝔭.asIdeal) :
    eps σ.toRingEquiv = (-1 : ℂ) ^ ((Ideal.absNorm 𝔭.asIdeal - 1) / 2) := by
  have h := s.on_torsion Complex.I_pow_four hi (by norm_num; exact h4)
  have ho : Odd (Ideal.absNorm 𝔭.asIdeal) := by
    apply (neg_one_pow_eq_neg_one_iff_odd (R := ℂ) (by norm_num)).mp
    rw [← Complex.I_sq, pow_right_comm, ← h, ← map_pow, Complex.I_sq, map_neg, map_one]
  obtain ⟨a, ha⟩ := ho
  change σ Complex.I / Complex.I = _
  rw [h, ha, pow_succ, mul_div_cancel_right₀ _ Complex.I_ne_zero, pow_mul, Complex.I_sq,
    show (2 * a + 1 - 1) / 2 = a by omega]

end Lift

/-- The local exclusions in §7.1. The input `x` may be non-integral globally.
We require only the radicands to be units, not an extra unit hypothesis on their roots. -/
structure GoodPrime (p : Block k) (x : K) (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔓 : HeightOneSpectrum (𝓞 E)) : Prop where
  integral : 𝔭.valuation K x ≤ 1
  eight : (8 : 𝓞 K) ∉ 𝔭.asIdeal
  order : (p.m : 𝓞 K) ∉ 𝔭.asIdeal
  zeta_mem : principal p.m ∈ E
  root_mem : ∀ v, p.root (algebraMap K ℂ x) 1 v ∈ E
  units : ∀ v : (ZMod p.m)ˣ, 𝔓.valuation E (p.localB (algebraMap K E x) 8⁻¹
    ((⟨principal p.m, zeta_mem⟩ : E) ^ v.val.val)) = 1

namespace GoodPrime

variable (G : GoodPrime p x 𝔭 𝔓) (hx : ‖algebraMap K ℂ x‖ < 1) (s : Lift 𝔭 𝔓 σ)

/-- Reduction in the *ground* residue field. -/
def residue : 𝓞 K ⧸ 𝔭.asIdeal := reduction 𝔭 (localize 𝔭 x G.integral)

include G in
private lemma integral_above : 𝔓.valuation E (algebraMap K E x) ≤ 1 := by
  rw [← HeightOneSpectrum.valuation_liesOver E 𝔭 𝔓]
  exact pow_le_one₀ zero_le G.integral

include G in
private lemma eighth_integral : 𝔓.valuation E (8 : E)⁻¹ ≤ 1 := by
  have h : (8 : 𝓞 E) ∉ 𝔓.asIdeal := by
    simpa only [map_ofNat] using mt (𝔓.asIdeal.mem_of_liesOver 𝔭.asIdeal (8 : 𝓞 K)).mpr G.eight
  have hv := (𝔓.valuation_eq_one_iff_notMem (K := E)).mpr h
  rw [map_ofNat] at hv
  rw [map_inv₀, hv, inv_one]

omit [𝔓.asIdeal.LiesOver 𝔭.asIdeal] in
private lemma zeta_integral : 𝔓.valuation E (⟨principal p.m, G.zeta_mem⟩ : E) ≤ 1 := by
  have he : (⟨principal p.m, G.zeta_mem⟩ : E) ^ p.m = 1 :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact (principal_primitive p.m).pow_eq_one)
  apply (pow_le_one_iff_of_nonneg zero_le (NeZero.ne p.m)).mp
  rw [← map_pow, he, map_one]

omit [𝔓.asIdeal.LiesOver 𝔭.asIdeal] in
include hx in
private lemma root_integral (v : (ZMod p.m)ˣ) :
    𝔓.valuation E (⟨_, G.root_mem v⟩ : E) ≤ 1 := by
  have he : (⟨_, G.root_mem v⟩ : E) ^ p.m =
      p.localB (algebraMap K E x) 8⁻¹ ((⟨principal p.m, G.zeta_mem⟩ : E) ^ v.val.val) := by
    apply E.val.injective
    rw [map_pow, p.map_localB, map_inv₀, map_ofNat, map_pow, p.localB_complex]
    exact p.root_pow hx v
  apply (pow_le_one_iff_of_nonneg zero_le (NeZero.ne p.m)).mp
  rw [← map_pow, he, G.units]

omit [NumberField K] in
private lemma localB_unit (u e z : 𝔓.valuationSubringAtPrime E) (i : ℕ)
    (h : 𝔓.valuation E (p.localB (u : E) (e : E) ((z : E) ^ i)) = 1) :
    reduction 𝔓 (p.localB u e (z ^ i)) ≠ 0 := by
  apply reduction_ne
  change 𝔓.valuation E (algebraMap (𝔓.valuationSubringAtPrime E) E (p.localB u e (z ^ i))) = 1
  rw [p.map_localB, map_pow]
  exact h

/-- The same reduction works with exponent one for inertia. -/
def modelOfCongr (Q : ℕ) (τ : Gal(E/K)) (ht : ∀ y : E, σ (y : ℂ) = (τ y : ℂ))
    (hc : ∀ a : 𝓞 E, RingOfIntegers.mapRingHom τ.toRingHom a - a ^ Q ∈ 𝔓.asIdeal) :
    Model p x σ Q (𝔓.valuationSubringAtPrime E) (𝓞 E ⧸ 𝔓.asIdeal) where
  emb := E.val.toRingHom.comp (algebraMap (𝔓.valuationSubringAtPrime E) E)
  inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  red := reduction 𝔓
  point := localize 𝔓 (algebraMap K E x) G.integral_above
  eighth := localize 𝔓 (8 : E)⁻¹ G.eighth_integral
  zeta := localize 𝔓 _ G.zeta_integral
  roots v := localize 𝔓 _ (G.root_integral hx v)
  point_spec := rfl
  eighth_spec := by
    change E.val (8 : E)⁻¹ = _
    rw [map_inv₀, map_ofNat]
  zeta_spec := rfl
  roots_spec _ := rfl
  m_ne := by
    have h : (p.m : 𝓞 E) ∉ 𝔓.asIdeal := by
      simpa only [map_natCast] using mt (𝔓.asIdeal.mem_of_liesOver 𝔭.asIdeal (p.m : 𝓞 K)).mpr G.order
    simpa only [map_natCast] using mt (Ideal.Quotient.eq_zero_iff_mem (I := 𝔓.asIdeal)).mp h
  units v := localB_unit _ _ _ _ (G.units v)
  frob y z h := by
    apply reduction_frob 𝔓 τ.toRingHom _ hc
    apply Subtype.ext
    exact h.trans (ht y)

/-- Instantiate the abstract reduction model on the valuation ring of `E` at `𝔓`. -/
def model : Model p x σ (Ideal.absNorm 𝔭.asIdeal) (𝔓.valuationSubringAtPrime E) (𝓞 E ⧸ 𝔓.asIdeal) :=
  G.modelOfCongr hx _ s.τ s.extendsTo s.congr

theorem residue_compat :
    algebraMap (𝓞 K ⧸ 𝔭.asIdeal) (𝓞 E ⧸ 𝔓.asIdeal) G.residue =
      (G.model hx s).red (G.model hx s).point := by
  obtain ⟨n, d, h⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer x G.integral
  have hd := mt (𝔓.asIdeal.mem_of_liesOver 𝔭.asIdeal d.val).mpr d.property
  have he : algebraMap K E x * (algebraMap (𝓞 K) (𝓞 E) d.val : E) =
      (algebraMap (𝓞 K) (𝓞 E) n : E) := by
    have hh := congrArg (algebraMap K E) h
    rw [map_mul] at hh
    exact hh
  rw [residue, reduction_fraction 𝔭 _ d.property h, map_div₀,
    Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.algebraMap_mk_of_liesOver]
  exact (reduction_fraction 𝔓 G.integral_above hd he).symm

include G hx s in
/-- The full factor formula over the actual ground residue field. -/
theorem frobenius (a : ZMod p.m) :
    AdjoinRoot.mk (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal))
        (p.frobPolynomial G.residue (Ideal.absNorm 𝔭.asIdeal) a) =
      AdjoinRoot.root (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal)) ^
        ((Ideal.absNorm 𝔭.asIdeal : ZMod p.m) * a * p.frobIndex x hx σ).val :=
  (G.model hx s).in_quotient hx _ G.residue (G.residue_compat hx s) a

include G hx s in
/-- Matching the single test at `a = Q⁻¹` detects exactly the complex phase of `σ`. -/
theorem read_index (j : ZMod p.m) :
    AdjoinRoot.mk (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal))
        (p.frobPolynomial G.residue (Ideal.absNorm 𝔭.asIdeal) (Ideal.absNorm 𝔭.asIdeal : ZMod p.m)⁻¹) =
      AdjoinRoot.root (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal)) ^ j.val ↔
        j = p.frobIndex x hx σ :=
  (G.model hx s).read_index hx _ G.residue (G.residue_compat hx s) j

include G hx in
/-- The ground computation has exactly one solution, without fixing any Frobenius
lift. For each such lift, `read_index` identifies this solution with its phase. -/
theorem unique_index [FiniteDimensional K E] [IsGalois K E] :
    ∃! j : ZMod p.m,
      AdjoinRoot.mk (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal))
          (p.frobPolynomial G.residue (Ideal.absNorm 𝔭.asIdeal) (Ideal.absNorm 𝔭.asIdeal : ZMod p.m)⁻¹) =
        AdjoinRoot.root (cyclotomic p.m (𝓞 K ⧸ 𝔭.asIdeal)) ^ j.val := by
  obtain ⟨σ, ⟨s⟩⟩ := exists_lift 𝔭 𝔓
  exact ⟨p.frobIndex x hx σ, (G.read_index hx s _).mpr rfl, fun j h => (G.read_index hx s j).mp h⟩

end GoodPrime
end TorsionFields.LocalFrobenius
