import Research.Geometry.Comparison
import Universal.Artin

/-! Cofinite generation by arithmetic Frobenius lifts, via signed reciprocity
applied over the fixed field of each cyclic subgroup. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField L] in
/-- Pull a Frobenius congruence on the complex realization back to the original field. -/
private lemma frobenius_conjugate [Algebra K ℂ] {M : IntermediateField K ℂ}
    [FiniteDimensional K M] (e : L ≃ₐ[K] M) (v : Place K) {σ : Gal(M/K)}
    (hσ : IsArithmeticFrobenius M v.asIdeal σ) :
    ∃ w : Place L, FrobAt v w (e.symm.autCongr σ) := by
  have : NumberField M := NumberField.of_module_finite K M
  obtain ⟨q⟩ : Nonempty (v.asIdeal.primesOver (𝓞 M)) := inferInstance
  let i := RingOfIntegers.mapAlgEquiv e
  let p := q.val.comap i
  have hp : p.LiesOver v.asIdeal := Ideal.comap_liesOver q.val v.asIdeal i
  refine ⟨⟨p, Ideal.comap_isPrime i q.val, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot p⟩,
    hp, fun z => ?_⟩
  change i (e.symm.autCongr σ • z - z ^ norm v) ∈ q.val
  have he : i (e.symm.autCongr σ • z) = RingOfIntegers.mapRingHom σ.toRingHom (i z) := by
    apply RingOfIntegers.ext
    exact e.apply_symm_apply (σ (e z))
  rw [map_sub, map_pow, he]
  exact (hσ q.val inferInstance (q.val.over_def v.asIdeal).symm).2 (i z)

/-- Enlarge a supplying modulus by `I`, so that every prime used to generate
its ray group avoids the prescribed ideal. -/
private lemma abelian_generate [IsAbelianGalois K L] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (H : Subgroup Gal(L/K))
    (hH : ∀ (v : Place K) (w : Place L) (σ : Gal(L/K)),
      ¬ I ≤ v.asIdeal → FrobAt v w σ → σ ∈ H) (σ : Gal(L/K)) : σ ∈ H := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  let i : L →ₐ[K] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange
  have hM := CFTTransport.finiteAbelian_fieldRange K i
  have : FiniteDimensional K i.fieldRange := hM.1
  have : IsGalois K i.fieldRange := hM.2.1
  obtain ⟨m, hm⟩ := (cft K).cofinal _ hM
  let n : Modulus K := ⟨m.finite * I, mul_ne_zero m.finite_ne_bot hI, m.realPlaces⟩
  have hd : m.Divides n := ⟨Ideal.mul_le_left, Finset.Subset.refl _⟩
  have hn : i.fieldRange ≤ ray n := hm.trans ((cft K).rayField_mono_verified hd)
  obtain ⟨τ, rfl⟩ := e.symm.autCongr.surjective σ
  obtain ⟨c, rfl⟩ := Ray.label_onto hn τ
  obtain ⟨A, rfl⟩ := idealClass_surjective_exact n c
  refine primeTo_induction_on_prime (Q := fun B =>
    e.symm.autCongr (Ray.label hn (idealClass n B)) ∈ H) A ?_ ?_
  · rw [map_one, map_one, map_one]
    exact H.one_mem
  intro P B hP hB
  rw [map_mul, map_mul, map_mul]
  refine H.mul_mem ?_ hB
  let v : Place K := ⟨P.val, hP, P.2.1⟩
  obtain ⟨w, hw⟩ := frobenius_conjugate e v (Ray.frobenius hn P hP)
  refine hH v w _ ?_ hw
  intro hIv
  have hle : n.finite ≤ P.val := (show n.finite ≤ I from Ideal.mul_le_right).trans hIv
  exact hP.ne_top ((sup_eq_left.mpr hle).symm.trans P.2.2)

/-- At a possibly ramified prime the lifts need not be unique. If `τ` is one
lift, and `σ` induces its `f`-th power, then `σ * (τ ^ f)⁻¹ * τ` is another
lift. Thus a subgroup containing every lift contains `σ` as well. -/
private lemma mem_of_residue_power [IsGalois K L] (H : Subgroup Gal(L/K))
    (v : Place K) (w : Place L) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hH : ∀ τ, FrobAt v w τ → τ ∈ H) (f : ℕ) (σ : Gal(L/K))
    (hσ : ∀ z : 𝓞 L, σ • z - z ^ (norm v ^ f) ∈ w.asIdeal) : σ ∈ H := by
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) w.asIdeal
  have ht : FrobAt v w τ := by
    refine ⟨hw, fun z => ?_⟩
    have hz := hτ z
    rw [← w.asIdeal.over_def v.asIdeal] at hz
    exact hz
  let π := Ideal.Quotient.mk w.asIdeal
  have step (z : 𝓞 L) : π (τ • z) = π z ^ norm v := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (ht.2 z)
  have iter (n : ℕ) (z : 𝓞 L) : π ((τ ^ n) • z) = π z ^ (norm v ^ n) := by
    induction n with
    | zero => rw [pow_zero, one_smul, pow_zero, pow_one]
    | succ n ih => rw [pow_succ' τ, mul_smul, step, ih, ← pow_mul, pow_succ]
  have he (z : 𝓞 L) : π (σ • z) = π ((τ ^ f) • z) := by
    rw [iter, ← map_pow]
    exact Ideal.Quotient.eq.mpr (hσ z)
  have hτH := hH τ ht
  refine (H.mul_mem_cancel_right (H.inv_mem (H.pow_mem hτH f))).mp ?_
  refine (H.mul_mem_cancel_right hτH).mp (hH _ ⟨hw, fun z => ?_⟩)
  apply Ideal.Quotient.eq.mp
  change π ((σ * (τ ^ f)⁻¹ * τ) • z) = π (z ^ norm v)
  rw [mul_smul, mul_smul, he, smul_inv_smul, step, map_pow]

/-- The arithmetic Frobenius lifts outside any finite set of base primes
generate the entire Galois group. -/
theorem frobenius_generate (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Set (Place K)) (hS : S.Finite) :
    Subgroup.closure {σ : Gal(L/K) | ∃ (v : Place K) (w : Place L), v ∉ S ∧ FrobAt v w σ} = ⊤ := by
  let H := Subgroup.closure {σ : Gal(L/K) | ∃ (v : Place K) (w : Place L), v ∉ S ∧ FrobAt v w σ}
  let D := ∏ v ∈ hS.toFinset, v.asIdeal
  have hD : D ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot
  refine (Subgroup.eq_top_iff' H).mpr fun σ => ?_
  let E := fixedField (Subgroup.zpowers σ)
  have hE : E.fixingSubgroup = Subgroup.zpowers σ := fixingSubgroup_fixedField _
  have : IsCyclic E.fixingSubgroup := by rw [hE]; infer_instance
  have : IsCyclic Gal(L/E) :=
    isCyclic_of_surjective E.fixingSubgroupEquiv E.fixingSubgroupEquiv.surjective
  have : IsAbelianGalois E L := {}
  let t : Gal(L/E) := E.fixingSubgroupEquiv ⟨σ, by rw [hE]; exact Subgroup.mem_zpowers _⟩
  let r : Gal(L/E) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  change t ∈ H.comap r
  let I := D.map (algebraMap (𝓞 K) (𝓞 E))
  refine abelian_generate I (Ideal.map_ne_bot_of_ne_bot hD) (H.comap r) ?_ t
  intro u w τ hu hτ
  let v := u.under (𝓞 K)
  have huv : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hwu : w.asIdeal.LiesOver u.asIdeal := hτ.1
  have hv : v ∉ S := by
    intro h
    have hd : v.asIdeal ∣ D := Finset.dvd_prod_of_mem (fun p : Place K => p.asIdeal)
      (hS.mem_toFinset.mpr h)
    have hle : D ≤ v.asIdeal := Ideal.dvd_iff_le.mp hd
    exact hu (Ideal.map_le_iff_le_comap.mpr hle)
  refine mem_of_residue_power H v w (Ideal.LiesOver.trans _ u.asIdeal _)
    (fun γ hγ => Subgroup.subset_closure ⟨v, w, hv, hγ⟩)
    (u.asIdeal.inertiaDeg (𝓞 K)) (r τ) ?_
  have hn : norm v ^ u.asIdeal.inertiaDeg (𝓞 K) = norm u :=
    Ideal.absNorm_pow_inertiaDeg v.asIdeal u.asIdeal
  rw [hn]
  exact hτ.2

#print axioms frobenius_generate

end TorsionFields.Geometry
