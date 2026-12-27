import Research.Geometry.DerivationFree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Etale.Kaehler

noncomputable section

namespace TorsionFields.Geometry.DerivationFree

open MvPolynomial KaehlerDifferential
open Finsupp (single)

variable {k σ : Type*} [Field k]

private lemma exists_pderiv_ne_zero [CharZero k] (p : MvPolynomial σ k)
    (hp : p ≠ 0) (hd : p.totalDegree ≠ 0) :
    ∃ i, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr hp)
    (fun m ↦ m.sum fun _ n ↦ n)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hd (he.trans (Finsupp.sum_zero_index))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  have hder : pderiv i p ≠ 0 := by
    apply support_nonempty.mp
    refine ⟨m - single i 1, mem_support_iff.mpr ?_⟩
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi]
    exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)
  refine ⟨i, hder, ?_⟩
  obtain ⟨n, hn, hn'⟩ := (pderiv i p).support.exists_mem_eq_sup (support_nonempty.mpr hder)
    (fun n ↦ n.sum fun _ e ↦ e)
  rw [mem_support_iff, coeff_pderiv] at hn
  have hle := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  rw [totalDegree, hn']
  exact hle

/-- A proper ideal stable under all coordinate derivatives in characteristic zero
is zero. Variables need not be finite in number. -/
theorem differentialSimple_mvPolynomial [CharZero k] (I : Ideal (MvPolynomial σ k))
    (hI : ∀ i p, p ∈ I → pderiv i p ∈ I) (hp : I ≠ ⊤) : I = ⊥ := by
  rw [← le_bot_iff]
  intro p h
  rw [Ideal.mem_bot]
  induction p using (measure (totalDegree (R := k) (σ := σ))).wf.induction with
  | h p ih =>
    by_contra hn
    by_cases hz : p.totalDegree = 0
    · have he := totalDegree_eq_zero_iff_eq_C.mp hz
      have hc : p.coeff 0 ≠ 0 := C_ne_zero.mp (he ▸ hn)
      exact hp (I.eq_top_of_isUnit_mem h (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C))
    obtain ⟨i, hne, hlt⟩ := exists_pderiv_ne_zero p hn hz
    exact hne (ih _ hlt (hI i p h))

variable {A : Type*} [CommRing A] [Algebra (MvPolynomial σ k) A]
  (S : Submonoid (MvPolynomial σ k)) [IsLocalization S A]

include S in
/-- Contraction of a differential ideal to the polynomial ring is differential.
Mapping back recovers the ideal, including at non-closed points. -/
theorem differentialSimple_localization [CharZero k] (d : σ → A → A)
    (he : ∀ i p, d i (algebraMap (MvPolynomial σ k) A p) =
      algebraMap (MvPolynomial σ k) A (pderiv i p))
    (I : Ideal A) (hI : ∀ i a, a ∈ I → d i a ∈ I) (hp : I ≠ ⊤) : I = ⊥ := by
  have hc : I.under (MvPolynomial σ k) = ⊥ := by
    refine differentialSimple_mvPolynomial _ ?_ (Ideal.comap_ne_top _ hp)
    intro i p h
    change algebraMap (MvPolynomial σ k) A (pderiv i p) ∈ I
    rw [← he]
    exact hI _ _ h
  rw [← IsLocalization.map_under S A I, hc, Ideal.map_bot]

variable [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]

/-- Coordinate derivatives on a localization, obtained by base change on absolute
Kähler differentials. -/
def localizedPDeriv (i : σ) : Derivation k A A := by
  let P := MvPolynomial σ k
  have : Algebra.FormallyEtale P A := Algebra.FormallyEtale.of_isLocalization S
  let e := tensorKaehlerEquivOfFormallyEtale k P A
  let L := (Algebra.linearMap P A).comp (pderiv i).liftKaehlerDifferential
  exact ((L.liftBaseChange A).comp e.symm.toLinearMap).compDer (D k A)

@[simp]
theorem localizedPDeriv_algebraMap (i : σ) (p : MvPolynomial σ k) :
    localizedPDeriv S i (algebraMap (MvPolynomial σ k) A p) =
      algebraMap (MvPolynomial σ k) A (pderiv i p) := by
  let P := MvPolynomial σ k
  have : Algebra.FormallyEtale P A := Algebra.FormallyEtale.of_isLocalization S
  let L := (Algebra.linearMap P A).comp (pderiv i).liftKaehlerDifferential
  change (L.liftBaseChange A) ((tensorKaehlerEquivOfFormallyEtale k P A).symm
    (D k A (algebraMap P A p))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  exact congrArg (algebraMap (MvPolynomial σ k) A) ((pderiv i).liftKaehlerDifferential_comp_D p)

variable [CharZero k]

theorem differentialSimple_localizedPDeriv (I : Ideal A)
    (hI : ∀ i a, a ∈ I → localizedPDeriv S i a ∈ I) (hp : I ≠ ⊤) : I = ⊥ :=
  differentialSimple_localization S (fun i ↦ localizedPDeriv S i)
    (localizedPDeriv_algebraMap S) I hI hp

variable {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
  (δ : σ → M →+ M) (h : ∀ i (a : A) x, δ i (a • x) = localizedPDeriv S i a • x + a • δ i x)

include h

/-- Finite modules with coordinate connections are free at every prime.
The connection operators need not commute. -/
theorem free_atPrime_of_pderiv (p : Ideal A) [p.IsPrime] :
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  free_atPrime_of_connection (fun i ↦ localizedPDeriv S i)
    (differentialSimple_localizedPDeriv S) δ h p

theorem flat_of_pderiv : Module.Flat A M :=
  flat_of_connection (fun i ↦ localizedPDeriv S i) (differentialSimple_localizedPDeriv S) δ h

theorem subsingleton_of_pderiv_of_rank_eq_zero [IsDomain A] (hr : Module.rank A M = 0) :
    Subsingleton M :=
  subsingleton_of_rank_eq_zero (fun i ↦ localizedPDeriv S i)
    (differentialSimple_localizedPDeriv S) δ h hr

end TorsionFields.Geometry.DerivationFree

#print axioms TorsionFields.Geometry.DerivationFree.differentialSimple_localization
#print axioms TorsionFields.Geometry.DerivationFree.differentialSimple_localizedPDeriv
#print axioms TorsionFields.Geometry.DerivationFree.free_atPrime_of_pderiv
#print axioms TorsionFields.Geometry.DerivationFree.flat_of_pderiv
#print axioms TorsionFields.Geometry.DerivationFree.subsingleton_of_pderiv_of_rank_eq_zero
