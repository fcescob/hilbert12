import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! Unramified coefficient rings, Frobenius and extension to an algebraically closed residue field. -/
noncomputable section
namespace TorsionFields.Geometry.WittDVR
open IsLocalRing

section Finiteness

variable {R : Type*} [CommRing R]

private theorem precomplete_pi (I : Ideal R) [IsPrecomplete I R] (ι : Type*) [Finite ι] :
    IsPrecomplete I (ι → R) where
  prec' f hf := by
    classical
    have coord (J : Ideal R) (u v : ι → R) :
        u ≡ v [SMOD J • (⊤ : Submodule R (ι → R))] ↔
        ∀ i, u i ≡ v i [SMOD J • (⊤ : Submodule R R)] := by
      have eq : (J • ⊤ : Submodule R (ι → R)) =
          Submodule.pi Set.univ (fun _ : ι => J • (⊤ : Submodule R R)) := by
        rw [← Submodule.iSup_map_single]
        simp_rw [Submodule.map_smul'']
        rw [← Submodule.smul_iSup, Submodule.iSup_map_single, Submodule.pi_top]
      simp only [SModEq.sub_mem, eq, Submodule.mem_pi, Set.mem_univ, forall_const, Pi.sub_apply]
    choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun n => f n i)
      (fun {_ _} h => (coord _ _ _).mp (hf h) i)
    exact ⟨L, fun n => (coord _ _ _).mpr fun i => hL i n⟩

/-- Lifts of the elements of the residue field generate the extension: the free module on
these lifts is precomplete, and it suffices to check surjectivity modulo the maximal ideal. -/
theorem finite_of_map_maximalIdeal_eq {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsPrecomplete (maximalIdeal R) R]
    [IsHausdorff (maximalIdeal S) S] [Finite (ResidueField S)]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) : Module.Finite R S := by
  classical
  let := Fintype.ofFinite (ResidueField S)
  have := precomplete_pi (maximalIdeal R) (ResidueField S)
  have : IsHausdorff (maximalIdeal R) S := by
    rw [← IsHausdorff.map_algebraMap_iff (S := S), h]
    infer_instance
  choose s hs using residue_surjective (R := S)
  apply Module.Finite.of_surjective (Fintype.linearCombination R s)
  apply surjective_of_mkQ_comp_surjective (I := maximalIdeal R)
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨Pi.single (residue S y) 1, ?_⟩
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Ideal.smul_top_eq_map, h]
  change s (residue S y) - y ∈ maximalIdeal S
  rw [← residue_eq_zero_iff, map_sub, hs, sub_self]

end Finiteness

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- The canonical inclusion of the Witt vectors of the prime field. -/
def padicHom : ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom

theorem padicHom_injective : Function.Injective (padicHom p k) :=
  (WittVector.map_injective (ZMod.castHom (dvd_refl p) k) (RingHom.injective _)).comp
    (WittVector.equiv p).symm.injective

instance charZero : CharZero (WittVector p k) :=
  charZero_of_injective_ringHom (padicHom_injective p k)

scoped instance padicAlgebra : Algebra ℤ_[p] (WittVector p k) := (padicHom p k).toAlgebra

scoped instance padicFaithfulSMul : FaithfulSMul ℤ_[p] (WittVector p k) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (padicHom_injective p k)

theorem constantCoeff_padicHom (x : ℤ_[p]) :
    WittVector.constantCoeff (padicHom p k x) =
      ZMod.castHom (dvd_refl p) k (PadicInt.toZMod x) := by
  let a := (PadicInt.toZMod x).val
  have ha : PadicInt.toZMod (a : ℤ_[p]) = PadicInt.toZMod x := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hd : (p : ℤ_[p]) ∣ x - (a : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, ha, sub_self]
  obtain ⟨y, hy⟩ := hd
  have h := congrArg (WittVector.constantCoeff.comp (padicHom p k)) hy
  rw [map_sub, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero k p, zero_mul,
    sub_eq_zero] at h
  rw [← ha, map_natCast, map_natCast]
  exact h

section Perfect

variable [PerfectRing k p]

theorem ker_constantCoeff :
    RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) = maximalIdeal (WittVector p k) :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (WittVector.constantCoeff_surjective p))

theorem maximalIdeal_eq : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
  (ker_constantCoeff p k).symm.trans WittVector.ker_constantCoeff

instance complete : IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
  rw [maximalIdeal_eq]
  infer_instance

theorem map_maximalIdeal_padicHom :
    (maximalIdeal ℤ_[p]).map (padicHom p k) = maximalIdeal (WittVector p k) := by
  rw [PadicInt.maximalIdeal_eq_span_p, maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    map_natCast]

instance local_padicHom : IsLocalHom (padicHom p k) :=
  ((local_hom_TFAE _).out 1 3).mpr (map_maximalIdeal_padicHom p k).le

/-- The usual local-ring residue field is canonically the coefficient field. -/
def residueEquiv : ResidueField (WittVector p k) ≃+* k :=
  (Ideal.quotEquivOfEq (ker_constantCoeff p k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.constantCoeff_surjective p))

theorem residueEquiv_residue (x : WittVector p k) :
    residueEquiv p k (residue _ x) = WittVector.constantCoeff x := rfl

instance charP_residue : CharP (ResidueField (WittVector p k)) p :=
  charP_of_injective_ringHom (f := (residueEquiv p k).symm.toRingHom)
    (residueEquiv p k).symm.injective p

scoped instance residueAlgebra : Algebra (ZMod p) (ResidueField (WittVector p k)) :=
  ZMod.algebra _ _

theorem card_residue : Nat.card (ResidueField (WittVector p k)) = Nat.card k :=
  Nat.card_congr (residueEquiv p k).toEquiv

theorem residue_frobenius (x : WittVector p k) :
    residue _ (WittVector.frobeniusEquiv p k x) = residue _ x ^ p := by
  apply (residueEquiv p k).injective
  rw [map_pow, residueEquiv_residue, residueEquiv_residue]
  exact WittVector.coeff_frobenius_charP p x 0

theorem frobenius_padicHom (x : ℤ_[p]) :
    WittVector.frobeniusEquiv p k (padicHom p k x) = padicHom p k x := by
  ext n
  rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, padicHom,
    RingHom.comp_apply, WittVector.map_coeff, ← map_pow, ZMod.pow_card]

end Perfect

section Finite

variable [Finite k]

instance finite_residue : Finite (ResidueField (WittVector p k)) :=
  Finite.of_equiv k (residueEquiv p k).symm.toEquiv

scoped instance finite_padic : Module.Finite ℤ_[p] (WittVector p k) :=
  finite_of_map_maximalIdeal_eq (map_maximalIdeal_padicHom p k)

theorem frobeniusEquiv_pow {a : ℕ} (h : Nat.card k = p ^ a) :
    WittVector.frobeniusEquiv p k ^ a = 1 := by
  let := Fintype.ofFinite k
  ext x n
  rw [RingAut.coe_pow, WittVector.frobeniusEquiv_apply, WittVector.iterate_frobenius_coeff,
    ← h, Nat.card_eq_fintype_card, FiniteField.pow_card, RingAut.one_apply]

theorem frobenius_pow {a : ℕ} (h : Nat.card k = p ^ a) :
    (WittVector.frobeniusEquiv p k).toRingHom ^ a = 1 := by
  apply RingHom.ext
  intro x
  rw [RingHom.coe_pow, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← RingAut.coe_pow,
    frobeniusEquiv_pow p k h]
  rfl

end Finite

/-- Extension of coefficients to the Witt ring with algebraically closed residue field. -/
def toClosure : WittVector p k →+* WittVector p (AlgebraicClosure k) :=
  WittVector.map (algebraMap k (AlgebraicClosure k))

omit [CharP k p] in
theorem toClosure_injective : Function.Injective (toClosure p k) :=
  WittVector.map_injective _ (RingHom.injective _)

omit [CharP k p] in
theorem constantCoeff_toClosure (x : WittVector p k) :
    WittVector.constantCoeff (toClosure p k x) =
      algebraMap k (AlgebraicClosure k) (WittVector.constantCoeff x) := rfl

theorem toClosure_padicHom (x : ℤ_[p]) :
    toClosure p k (padicHom p k x) = padicHom p (AlgebraicClosure k) x := by
  have h := RingHom.ext_zmod ((algebraMap k (AlgebraicClosure k)).comp
    (ZMod.castHom (dvd_refl p) k)) (ZMod.castHom (dvd_refl p) (AlgebraicClosure k))
  ext n
  simp only [toClosure, padicHom, RingHom.comp_apply, WittVector.map_coeff]
  exact RingHom.congr_fun h _

instance local_toClosure [PerfectRing k p] : IsLocalHom (toClosure p k) := by
  apply ((local_hom_TFAE _).out 1 3).mpr
  rw [maximalIdeal_eq, maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]

theorem frobenius_toClosure [PerfectRing k p] (x : WittVector p k) :
    WittVector.frobeniusEquiv p (AlgebraicClosure k) (toClosure p k x) =
      toClosure p k (WittVector.frobeniusEquiv p k x) := by
  ext n
  simp only [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, toClosure,
    WittVector.map_coeff, map_pow]

/-- For finite `k`, the residue field after this extension is algebraic over the prime field. -/
scoped instance closureResidueIsAlgClosure [Finite k] :
    IsAlgClosure (ZMod p) (ResidueField (WittVector p (AlgebraicClosure k))) := by
  let := ZMod.algebra k p
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure k) :=
    .trans (ZMod p) k (AlgebraicClosure k)
  let e := residueEquiv p (AlgebraicClosure k)
  let g : ResidueField (WittVector p (AlgebraicClosure k)) →ₐ[ZMod p] AlgebraicClosure k :=
    { e.toRingHom with
      commutes' := fun x => RingHom.congr_fun (RingHom.ext_zmod
        (e.toRingHom.comp (algebraMap (ZMod p) _)) (algebraMap (ZMod p) _)) x }
  exact ⟨IsAlgClosed.of_ringEquiv _ _ e.symm, Algebra.IsAlgebraic.of_injective g g.injective⟩

#print axioms finite_of_map_maximalIdeal_eq
#print axioms padicHom_injective
#print axioms charZero
#print axioms padicFaithfulSMul
#print axioms constantCoeff_padicHom
#print axioms ker_constantCoeff
#print axioms maximalIdeal_eq
#print axioms complete
#print axioms map_maximalIdeal_padicHom
#print axioms local_padicHom
#print axioms residueEquiv_residue
#print axioms charP_residue
#print axioms card_residue
#print axioms residue_frobenius
#print axioms frobenius_padicHom
#print axioms finite_residue
#print axioms finite_padic
#print axioms frobeniusEquiv_pow
#print axioms frobenius_pow
#print axioms toClosure_injective
#print axioms constantCoeff_toClosure
#print axioms toClosure_padicHom
#print axioms local_toClosure
#print axioms frobenius_toClosure
#print axioms closureResidueIsAlgClosure
end TorsionFields.Geometry.WittDVR
