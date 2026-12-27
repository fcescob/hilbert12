import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LocalRing.Quotient

/-! Functoriality of the completed local ring and base change for finite local maps. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing

section Maps
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]

private lemma pow_le_comap (f : R →+* S) [IsLocalHom f] (n : ℕ) :
    maximalIdeal R ^ n ≤ (maximalIdeal S ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (map_maximalIdeal_le f) n

private noncomputable def mapLevel (f : R →+* S) [IsLocalHom f] (n : ℕ) :
    AdicCompletion (maximalIdeal R) R →+* S ⧸ maximalIdeal S ^ n :=
  (Ideal.quotientMap _ f (pow_le_comap f n)).comp (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom

private lemma mapLevel_compat (f : R →+* S) [IsLocalHom f] {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal S) h).comp (mapLevel f n) = mapLevel f m := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [mapLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact pow_le_comap f m (Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk _ h a))

/-- The pullback on completed local rings induced by a local ring homomorphism. -/
noncomputable def map (f : R →+* S) [IsLocalHom f] :
    AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S :=
  AdicCompletion.liftRingHom (maximalIdeal S) (mapLevel f) (mapLevel_compat f)

private lemma eval_map (f : R →+* S) [IsLocalHom f] (n : ℕ)
    (x : AdicCompletion (maximalIdeal R) R) :
    AdicCompletion.evalₐ (maximalIdeal S) n (map f x) =
      Ideal.quotientMap _ f (pow_le_comap f n) (AdicCompletion.evalₐ (maximalIdeal R) n x) :=
  AdicCompletion.evalₐ_liftRingHom _ (mapLevel f) (mapLevel_compat f) n x

@[simp] theorem map_algebraMap (f : R →+* S) [IsLocalHom f] (x : R) :
    map f (algebraMap R (AdicCompletion (maximalIdeal R) R) x) =
      algebraMap S (AdicCompletion (maximalIdeal S) S) (f x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_map, AlgHom.commutes, AlgHom.commutes]
  exact Ideal.quotientMap_mk

theorem map_comp (g : S →+* T) (f : R →+* S) [IsLocalHom g] [IsLocalHom f] :
    map (g.comp f) = (map g).comp (map f) := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [RingHom.comp_apply, eval_map, eval_map, eval_map]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

@[simp] theorem map_id (R : Type*) [CommRing R] [IsLocalRing R] :
    map (RingHom.id R) = RingHom.id (AdicCompletion (maximalIdeal R) R) := by
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [RingHom.id_apply, eval_map]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← ha, Ideal.quotientMap_mk, RingHom.id_apply]

instance [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) [IsLocalHom f] :
    IsLocalHom (map f) := by
  apply ((local_hom_TFAE _).out 1 3).mpr
  have h : (map f).comp (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
      (algebraMap S (AdicCompletion (maximalIdeal S) S)).comp f :=
    RingHom.ext (map_algebraMap f)
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, h]
  exact map_maximalIdeal_le _

end Maps

section Comparison
open AdicCompletion
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S}

/-- A comparison map extending the identity preserves representatives to the same precision. -/
private lemma compare_mk (fg : I.FG) (hIJ : I.map (algebraMap R S) ≤ J)
    (e : AdicCompletion I S →ₗ[R] AdicCompletion J S)
    (he : ∀ s, e (of I S s) = of J S s) (a : AdicCauchySequence I S) (n : ℕ) :
    evalₐ J n (e (mk I S a)) = Ideal.Quotient.mk (J ^ n) (a n) := by
  have ha : mk I S a - of I S (a n) ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I S)) := by
    rw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  have hb := Submodule.mem_map_of_mem (f := e) ha
  rw [map_sub, he, Submodule.map_smul''] at hb
  have hc := Submodule.smul_mono (le_refl (I ^ n)) le_top hb
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    IsScalarTower.algebraMap_eq R S (AdicCompletion J S), ← Ideal.map_map, Ideal.map_pow] at hc
  have hd := Ideal.map_mono (f := algebraMap S (AdicCompletion J S))
    (Ideal.pow_right_mono hIJ n) hc
  rw [← Submodule.restrictScalars_mem S, ← Ideal.smul_top_eq_map] at hd
  have hh := pow_smul_top_le_ker_eval J n hd
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hh
  rw [← evalₐ_of, ← factor_eval_eq_evalₐ J _ (by simp), ← factor_eval_eq_evalₐ J _ (by simp), hh]

/-- Cofinal powers identify the module completion and the ring completion, without a
choice of topologies. Reindexing a Cauchy sequence gives the inverse on elements. -/
private lemma compare_bijective (fg : I.FG) (hIJ : I.map (algebraMap R S) ≤ J)
    (hJI : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R S))
    (e : AdicCompletion I S →ₗ[R] AdicCompletion J S)
    (he : ∀ s, e (of I S s) = of J S s) : Function.Bijective e := by
  obtain ⟨k, hk⟩ := hJI
  have hpow (n : ℕ) {s : S} (hs : s ∈ J ^ ((k + 1) * n)) :
      s ∈ (I ^ n • ⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
    rw [pow_mul] at hs
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk) n hs
  have hn (n : ℕ) : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, rfl⟩ := mk_surjective _ _ x
    refine mk_zero_of _ _ _ ⟨0, fun n _ ↦ ⟨_, hn n, n, le_rfl, hpow n ?_⟩⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← compare_mk fg hIJ e he a, hx, _root_.map_zero]
  · intro y
    obtain ⟨a, rfl⟩ := mk_surjective _ _ y
    let b : AdicCauchySequence I S := ⟨fun n ↦ a ((k + 1) * n), by
      intro m n h
      apply SModEq.sub_mem.mpr
      apply hpow m
      exact Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk J (Nat.mul_le_mul_left _ h) a).symm⟩
    refine ⟨mk I S b, ext_evalₐ fun n ↦ ?_⟩
    rw [compare_mk fg hIJ e he, evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk J (hn n) a

end Comparison

section Finite
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsNoetherianRing R] {f : R →+* S} [IsLocalHom f]

/-- Completing a finite local map on both sides is base change on its target scheme. -/
theorem map_isPushout (hf : f.Finite) :
    letI := f.toAlgebra
    letI := (map f).toAlgebra
    letI : IsScalarTower R S (AdicCompletion (maximalIdeal S) S) :=
      .of_algebraMap_eq fun _ ↦ rfl
    letI : IsScalarTower R (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal S) S) :=
      .of_algebraMap_eq fun x ↦ (map_algebraMap f x).symm
    Algebra.IsPushout R (AdicCompletion (maximalIdeal R) R) S (AdicCompletion (maximalIdeal S) S) := by
  let := f.toAlgebra
  let := (map f).toAlgebra
  have : IsScalarTower R S (AdicCompletion (maximalIdeal S) S) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal S) S) :=
    .of_algebraMap_eq fun x ↦ (map_algebraMap f x).symm
  have : Module.Finite R S := hf
  have hpow : ∃ k : ℕ, maximalIdeal S ^ k ≤ (maximalIdeal R).map (algebraMap R S) := by
    let := Ideal.Quotient.field (maximalIdeal R)
    have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have : IsArtinianRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
      IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _
    exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _
  have hbase : IsBaseChange (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion.of (maximalIdeal R) S) :=
    .of_equiv (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) S)
      (fun x ↦ by simp)
  let j := (IsScalarTower.toAlgHom R S (AdicCompletion (maximalIdeal S) S)).toLinearMap
  let e := hbase.lift j
  have hbij : Function.Bijective e := compare_bijective (maximalIdeal R).fg_of_isNoetherianRing
    (map_maximalIdeal_le f) hpow (e.restrictScalars R) (hbase.lift_eq j)
  refine ⟨.of_equiv (hbase.equiv.trans (LinearEquiv.ofBijective e hbij)) ?_⟩
  intro x
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  exact hbase.lift_eq j x

/-- Finiteness survives completion at the two maximal ideals. -/
theorem map_finite (hf : f.Finite) : (map f).Finite := by
  let := f.toAlgebra
  let := (map f).toAlgebra
  have : IsScalarTower R (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal S) S) :=
    .of_algebraMap_eq fun x ↦ (map_algebraMap f x).symm
  have : Module.Finite R S := hf
  exact Module.Finite.equiv (map_isPushout hf).out.equiv

/-- Injectivity survives completion by flatness of the completed base. -/
theorem map_injective (hf : f.Finite) (hi : Function.Injective f) :
    Function.Injective (map f) := by
  let := f.toAlgebra
  let := (map f).toAlgebra
  have : IsScalarTower R S (AdicCompletion (maximalIdeal S) S) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal S) S) :=
    .of_algebraMap_eq fun x ↦ (map_algebraMap f x).symm
  have := map_isPushout hf
  intro x y h
  apply Algebra.TensorProduct.includeLeft_injective (R := R) (S := R)
    (A := AdicCompletion (maximalIdeal R) R) (B := S) hi
  apply (Algebra.IsPushout.equiv R (AdicCompletion (maximalIdeal R) R) S
    (AdicCompletion (maximalIdeal S) S)).injective
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul]
  exact congrArg (· * _) h

end Finite

#print axioms map_algebraMap
#print axioms map_comp
#print axioms map_id
#print axioms map_isPushout
#print axioms map_finite
#print axioms map_injective
end TorsionFields.Geometry.Disk
