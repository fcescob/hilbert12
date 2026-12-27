import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! Finite thickenings and the unique prime over a finite section in the completed disk. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open IsLocalRing PrimeSpectrum

variable {O R : Type*} [CommRing O] [CommRing R]

/-- The higher thickenings differ from the first quotient by a finitely generated
nilpotent kernel. This includes the zero ring at order zero. -/
theorem finite_quotient_pow [Algebra O R] [IsNoetherianRing R]
    (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) (n : ℕ) :
    Module.Finite O (R ⧸ I ^ n) := by
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; infer_instance
  | succ n =>
    have h : I ^ (n + 1) ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero n)
    refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ O h)
      (Ideal.Quotient.factor_surjective h) ?_ (IsNoetherian.noetherian _)
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)
    refine mem_nilradical.mpr ⟨n + 1, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr _)

/-- A finite module over a precomplete ring is precomplete. The tensor map is
surjective even when the ring and the module live in different universes. -/
private theorem precomplete_finite (J : Ideal O) [IsPrecomplete J O]
    (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M] : IsPrecomplete J M := by
  apply AdicCompletion.of_surjective_iff.mp
  intro x
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite J M x
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective J O a
    refine ⟨r • m, ?_⟩
    rw [map_smul, AdicCompletion.ofTensorProduct_tmul]
    exact (algebraMap_smul (AdicCompletion J O) r _).symm
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

private theorem precomplete_of_pow_le {J K : Ideal R} (h : J ≤ K)
    (hk : ∃ k : ℕ, K ^ k ≤ J) (hJ : IsPrecomplete J R) : IsPrecomplete K R := by
  obtain ⟨k, hk⟩ := hk
  have hpow (m : ℕ) : K ^ ((k + 1) * m) ≤ J ^ m := by
    rw [pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk) m
  refine ⟨fun f hf => ?_⟩
  obtain ⟨x, hx⟩ := hJ.prec (f := fun m => f ((k + 1) * m)) fun {m n} hmn =>
    SModEq.mono (Submodule.smul_mono_left (hpow m)) (hf (Nat.mul_le_mul_left _ hmn))
  exact ⟨x, fun n => (hf (Nat.le_mul_of_pos_left n (Nat.succ_pos k))).trans
    (SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono h n)) (hx n))⟩

variable [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  [Algebra O R] [IsLocalRing R] [IsNoetherianRing R]

/-- In a finite local algebra the maximal ideal is the radical of the extended
maximal ideal, so completeness passes to the maximal-adic filtration. -/
theorem isAdicComplete_finite_local (h : Module.Finite O R) :
    IsAdicComplete (maximalIdeal R) R := by
  let J := (maximalIdeal O).map (algebraMap O R)
  have hle : J ≤ maximalIdeal R := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal
      (R := O) (maximalIdeal R))).ge
  have hrad : maximalIdeal R ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro p ⟨hp, hp'⟩
    have he : maximalIdeal O = p.under O := (maximalIdeal.isMaximal O).eq_of_le
      Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.mp hp)
    have hm : (p.under O).IsMaximal := he ▸ maximalIdeal.isMaximal O
    exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under p hm)).ge
  have hJ : IsPrecomplete J R := IsPrecomplete.map_algebraMap_iff.mpr
    (precomplete_finite (maximalIdeal O) R)
  exact (isAdicComplete_iff _ _).mpr ⟨inferInstance, precomplete_of_pow_le hle
    (Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)) hJ⟩

theorem isAdicComplete_quotient (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) :
    IsAdicComplete (maximalIdeal R) (R ⧸ I) := by
  by_cases ht : I = ⊤
  · subst I; infer_instance
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [← IsAdicComplete.map_algebraMap_iff (S := R ⧸ I), Ideal.Quotient.algebraMap_eq,
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  exact isAdicComplete_finite_local hI

theorem isAdicComplete_quotient_pow (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) (n : ℕ) :
    IsAdicComplete (maximalIdeal R) (R ⧸ I ^ n) :=
  isAdicComplete_quotient _ (finite_quotient_pow I hI n)

local notation "R̂" => AdicCompletion (maximalIdeal R) R
local notation "ι̂" => algebraMap R R̂

/-- The canonical quotient map is the completion map on the finite `R`-module
`R ⧸ I`, under the tensor description of completion. -/
theorem completion_quotientMap_bijective (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) :
    Function.Bijective (Ideal.quotientMap (I.map ι̂) ι̂ (I := I) Ideal.le_comap_map) := by
  have := isAdicComplete_quotient I hI
  let e := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian
    (maximalIdeal R) (R ⧸ I)).symm
  let d := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R̂ I).symm
  have he : ⇑(Ideal.quotientMap (I.map ι̂) ι̂ (I := I) Ideal.le_comap_map) =
      d ∘ e ∘ AdicCompletion.of (maximalIdeal R) (R ⧸ I) := by
    funext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Function.comp_apply, Ideal.quotientMap_mk, e, d,
      AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of,
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
      Algebra.algebraMap_eq_smul_one, Ideal.Quotient.mk_eq_mk]
  rw [he]
  exact d.bijective.comp (e.bijective.comp (AdicCompletion.of_bijective _ _))

theorem completion_quotientMap_pow_bijective (I : Ideal R) (hI : Module.Finite O (R ⧸ I))
    (n : ℕ) : Function.Bijective (Ideal.quotientMap (I.map ι̂ ^ n) ι̂ (I := I ^ n)
      (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow ι̂ I n).le)) := by
  suffices ∀ (J : Ideal R̂) (h : (I ^ n).map ι̂ = J),
      Function.Bijective (Ideal.quotientMap J ι̂ (I := I ^ n)
        (Ideal.map_le_iff_le_comap.mp h.le)) from this _ (Ideal.map_pow ι̂ I n)
  rintro _ rfl
  exact completion_quotientMap_bijective _ (finite_quotient_pow I hI n)

/-- Completion leaves a quotient finite over the base unchanged, as an `O`-algebra. -/
def completionQuotientEquiv (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) :
    (R ⧸ I) ≃ₐ[O] (R̂ ⧸ I.map ι̂) :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ (I.map ι̂) (IsScalarTower.toAlgHom O R R̂)
    (I := I) Ideal.le_comap_map) (completion_quotientMap_bijective I hI)

@[simp] theorem completionQuotientEquiv_mk (I : Ideal R) (hI : Module.Finite O (R ⧸ I))
    (r : R) : completionQuotientEquiv I hI (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (I.map ι̂) (ι̂ r) := rfl

/-- Comparison on every ordinary thickening, before localization at the section. -/
def completionQuotientPowEquiv (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) (n : ℕ) :
    (R ⧸ I ^ n) ≃ₐ[O] (R̂ ⧸ I.map ι̂ ^ n) :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ (I.map ι̂ ^ n) (IsScalarTower.toAlgHom O R R̂)
    (I := I ^ n) (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow ι̂ I n).le))
    (completion_quotientMap_pow_bijective I hI n)

@[simp] theorem completionQuotientPowEquiv_mk (I : Ideal R) (hI : Module.Finite O (R ⧸ I))
    (n : ℕ) (r : R) : completionQuotientPowEquiv I hI n (Ideal.Quotient.mk (I ^ n) r) =
      Ideal.Quotient.mk (I.map ι̂ ^ n) (ι̂ r) := rfl

theorem comap_map_completion (I : Ideal R) (hI : Module.Finite O (R ⧸ I)) :
    (I.map ι̂).comap ι̂ = I := by
  refine le_antisymm (fun r hr => ?_) Ideal.le_comap_map
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (completionQuotientEquiv I hI).injective
  rw [completionQuotientEquiv_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

/-- Even among arbitrary ideals, the extension is the unique ideal contracting to `I`. -/
theorem eq_map_completion_of_comap_eq (I : Ideal R) (hI : Module.Finite O (R ⧸ I))
    (J : Ideal R̂) (hJ : J.comap ι̂ = I) : J = I.map ι̂ := by
  have hle : I.map ι̂ ≤ J := Ideal.map_le_iff_le_comap.mpr hJ.ge
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨a, ha⟩ := (completionQuotientEquiv I hI).surjective (Ideal.Quotient.mk _ x)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [completionQuotientEquiv_mk] at ha
  have hd := Ideal.Quotient.eq.mp ha.symm
  have hr : r ∈ I := by
    rw [← hJ, Ideal.mem_comap]
    simpa only [sub_sub_cancel] using J.sub_mem hx (hle hd)
  simpa only [sub_add_cancel] using (I.map ι̂).add_mem hd (Ideal.mem_map_of_mem ι̂ hr)

variable (q : PrimeSpectrum R) (hq : Module.Finite O (R ⧸ q.asIdeal))

include hq in
theorem completedPrime_isPrime : (q.asIdeal.map ι̂).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain (completionQuotientEquiv q.asIdeal hq).symm
      (completionQuotientEquiv q.asIdeal hq).symm.injective)

/-- The point in the completed disk above a prime finite over the base. -/
def completedPrime : PrimeSpectrum R̂ := ⟨q.asIdeal.map ι̂, completedPrime_isPrime q hq⟩

@[simp] theorem completedPrime_asIdeal : (completedPrime q hq).asIdeal = q.asIdeal.map ι̂ := rfl

@[simp] theorem comap_completedPrime : PrimeSpectrum.comap ι̂ (completedPrime q hq) = q :=
  PrimeSpectrum.ext (comap_map_completion q.asIdeal hq)

include hq in
theorem asIdeal_eq_map_of_comap_eq (P : PrimeSpectrum R̂) (hP : P.asIdeal.comap ι̂ = q.asIdeal) :
    P.asIdeal = q.asIdeal.map ι̂ :=
  eq_map_completion_of_comap_eq q.asIdeal hq P.asIdeal hP

theorem eq_completedPrime (P : PrimeSpectrum R̂) (hP : PrimeSpectrum.comap ι̂ P = q) :
    P = completedPrime q hq :=
  PrimeSpectrum.ext (asIdeal_eq_map_of_comap_eq q hq P (congrArg PrimeSpectrum.asIdeal hP))

#print axioms finite_quotient_pow
#print axioms isAdicComplete_quotient_pow
#print axioms completion_quotientMap_pow_bijective
#print axioms completionQuotientPowEquiv
#print axioms completedPrime_isPrime
#print axioms comap_completedPrime
#print axioms asIdeal_eq_map_of_comap_eq
#print axioms eq_completedPrime
end TorsionFields.Geometry.Disk
