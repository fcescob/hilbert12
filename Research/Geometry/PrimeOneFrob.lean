import Research.Geometry.Comparison
import Universal.Prime.Acceleration

/-! Generation by arithmetic Frobenius lifts at primes of prime absolute norm.
The degree-one condition survives contraction from the cyclic fixed field,
so the lifted automorphisms themselves are Frobenius over the base field. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IntermediateField Module
open scoped Classical TorsionFields.Ray

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open PrimeEstimate in
/-- The degree-one prime test for an arbitrary signed modulus, with any
admissible upper bound for the logarithmic size of its finite part. -/
theorem ray_generate_prime_norm_le (m : Modulus K) {A : ℝ}
    (ha : 4.8 * (finrank ℚ K : ℝ) ≤ A) (hN : Real.log m.finite.absNorm ≤ A) :
    Subgroup.closure (idealClass m '' {P : PrimeTo m | P.val.IsPrime ∧ P.val.absNorm.Prime ∧
      (P.val.absNorm : ℝ) ≤ (5 * (logDisc K + A) + 2 * finrank ℚ K + 5)^2}) = ⊤ := by
  let B := 5 * (logDisc K + A) + 2 * finrank ℚ K + 5
  let H := Subgroup.closure (idealClass m '' {P : PrimeTo m | P.val.IsPrime ∧
    P.val.absNorm.Prime ∧ (P.val.absNorm : ℝ) ≤ B^2})
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  let : NumberField (quotientField m H) := quotientNumberField m H
  exact not_all_split m H (B := B) ha hN rfl (compares_of_estimate (estimate K))
    (compares_of_estimate (estimate (quotientField m H))) fun P hp hn hb =>
      Subgroup.subset_closure ⟨P, ⟨hp, hn, hb⟩, rfl⟩

/-- Degree-one primes generate every signed ray class group. -/
theorem ray_generate_prime_norm (m : Modulus K) :
    Subgroup.closure (idealClass m '' {P : PrimeTo m | P.val.IsPrime ∧ P.val.absNorm.Prime}) = ⊤ := by
  apply top_unique
  rw [← ray_generate_prime_norm_le m (le_max_left _ _) (le_max_right _ _)]
  exact Subgroup.closure_mono (Set.image_mono fun _ h => ⟨h.1, h.2.1⟩)

omit [NumberField K] [NumberField L] in
/-- A Frobenius congruence restricts along any equivariant field embedding. -/
lemma FrobAt.comap {M : Type} [Field M] [Algebra K M]
    {v : Place K} {w : Place L} {σ : Gal(L/K)} (hσ : FrobAt v w σ)
    (i : M →ₐ[K] L) {τ : Gal(M/K)} (hi : ∀ z, i (τ z) = σ (i z)) :
    ∃ u : Place M, FrobAt v u τ := by
  let j := RingOfIntegers.mapAlgHom i
  let p := w.asIdeal.comap j
  have : w.asIdeal.LiesOver v.asIdeal := hσ.1
  have hp : p.LiesOver v.asIdeal := Ideal.comap_liesOver w.asIdeal v.asIdeal j
  refine ⟨⟨p, Ideal.comap_isPrime j w.asIdeal, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot p⟩,
    hp, fun z => ?_⟩
  change j (τ • z - z ^ norm v) ∈ w.asIdeal
  have he : j (τ • z) = σ • j z := RingOfIntegers.ext (hi z)
  rw [map_sub, map_pow, he]
  exact hσ.2 (j z)

private lemma abelian_generate_prime_norm [IsAbelianGalois K L]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (H : Subgroup Gal(L/K))
    (hH : ∀ (v : Place K) (w : Place L) (σ : Gal(L/K)),
      ¬ I ≤ v.asIdeal → v.asIdeal.absNorm.Prime → FrobAt v w σ → σ ∈ H)
    (σ : Gal(L/K)) : σ ∈ H := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  let i : L →ₐ[K] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange
  have hM := CFTTransport.finiteAbelian_fieldRange K i
  have : FiniteDimensional K i.fieldRange := hM.1
  have : IsGalois K i.fieldRange := hM.2.1
  have : NumberField i.fieldRange := NumberField.of_module_finite K _
  obtain ⟨m, hm⟩ := (cft K).cofinal _ hM
  let n : Modulus K := ⟨m.finite * I, mul_ne_zero m.finite_ne_bot hI, m.realPlaces⟩
  have hd : m.Divides n := ⟨Ideal.mul_le_left, Finset.Subset.refl _⟩
  have hn : i.fieldRange ≤ ray n := hm.trans ((cft K).rayField_mono_verified hd)
  let φ : RayClass n →* Gal(L/K) := e.symm.autCongr.toMonoidHom.comp (Ray.label hn)
  obtain ⟨c, rfl⟩ := (show Function.Surjective φ from
    e.symm.autCongr.surjective.comp (Ray.label_onto hn)) σ
  suffices hh : ⊤ ≤ H.comap φ from hh (Subgroup.mem_top c)
  rw [← ray_generate_prime_norm n]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨P, ⟨hp, hnorm⟩, rfl⟩
  let v : Place K := ⟨P.val, hp, P.2.1⟩
  obtain ⟨q⟩ : Nonempty (v.asIdeal.primesOver (𝓞 i.fieldRange)) := inferInstance
  let u : Place i.fieldRange := ⟨q.val, inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.val⟩
  have hf : FrobAt v u (Ray.label hn (idealClass n P)) :=
    ⟨inferInstanceAs (q.val.LiesOver v.asIdeal),
      (Ray.frobenius hn P hp q.val inferInstance (q.val.over_def v.asIdeal).symm).2⟩
  obtain ⟨w, hw⟩ := hf.comap e.toAlgHom (τ := φ (idealClass n P))
    (fun z => e.apply_symm_apply _)
  refine hH v w _ ?_ hnorm hw
  intro hIv
  have hle : n.finite ≤ P.val := (show n.finite ≤ I from Ideal.mul_le_right).trans hIv
  exact hp.ne_top ((sup_eq_left.mpr hle).symm.trans P.2.2)

/-- Arithmetic Frobenius lifts at degree-one primes outside any finite set
of base primes generate the full Galois group. -/
theorem frobenius_generate_prime_norm (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Set (Place K)) (hS : S.Finite) :
    Subgroup.closure {σ : Gal(L/K) | ∃ (v : Place K) (w : Place L),
      v ∉ S ∧ v.asIdeal.absNorm.Prime ∧ FrobAt v w σ} = ⊤ := by
  let H := Subgroup.closure {σ : Gal(L/K) | ∃ (v : Place K) (w : Place L),
    v ∉ S ∧ v.asIdeal.absNorm.Prime ∧ FrobAt v w σ}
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
  refine abelian_generate_prime_norm I (Ideal.map_ne_bot_of_ne_bot hD) (H.comap r) ?_ t
  intro u w τ hu hp hτ
  let v := u.under (𝓞 K)
  have : u.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have : w.asIdeal.LiesOver u.asIdeal := hτ.1
  have hv : v ∉ S := by
    intro h
    have hd : v.asIdeal ∣ D := Finset.dvd_prod_of_mem (fun p : Place K => p.asIdeal)
      (hS.mem_toFinset.mpr h)
    exact hu (Ideal.map_le_iff_le_comap.mpr (Ideal.dvd_iff_le.mp hd))
  have he : v.asIdeal.absNorm = u.asIdeal.absNorm :=
    (hp.pow_eq_iff.mp (Ideal.absNorm_pow_inertiaDeg v.asIdeal u.asIdeal)).1
  refine Subgroup.subset_closure ⟨v, w, hv, he.symm ▸ hp, Ideal.LiesOver.trans _ u.asIdeal _, ?_⟩
  rw [show norm v = norm u from he]
  exact hτ.2

/-- No inverse generators are needed in the finite Galois group. -/
theorem frobenius_generate_prime_norm_monoid (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Set (Place K)) (hS : S.Finite) :
    Submonoid.closure {σ : Gal(L/K) | ∃ (v : Place K) (w : Place L),
      v ∉ S ∧ v.asIdeal.absNorm.Prime ∧ FrobAt v w σ} = ⊤ := by
  rw [← Subgroup.closure_toSubmonoid_of_finite, frobenius_generate_prime_norm K L S hS,
    Subgroup.top_toSubmonoid]

theorem exists_prime_norm_frobenius_prod [IsGalois K L]
    (S : Set (Place K)) (hS : S.Finite) (σ : Gal(L/K)) :
    ∃ l : List Gal(L/K), (∀ τ ∈ l, ∃ (v : Place K) (w : Place L),
      v ∉ S ∧ v.asIdeal.absNorm.Prime ∧ FrobAt v w τ) ∧ l.prod = σ := by
  exact Submonoid.exists_list_of_mem_closure
    ((frobenius_generate_prime_norm_monoid K L S hS).ge (Submonoid.mem_top σ))

variable [Algebra K ℂ]

/-- The two restrictions of a common automorphism have positive Frobenius
words at the same ordered list of degree-one primes, even if the two
extensions are not linearly disjoint. -/
theorem exists_prime_norm_frobenius_prod_pair (E F : IntermediateField K ℂ)
    [NumberField E] [NumberField F] [Normal K E] [Normal K F]
    (S : Set (Place K)) (hS : S.Finite) (σ : Gal(ℂ/K)) :
    ∃ l : List (Gal(E/K) × Gal(F/K)), (∀ τ ∈ l, ∃ (v : Place K) (w : Place E) (u : Place F),
      v ∉ S ∧ v.asIdeal.absNorm.Prime ∧ FrobAt v w τ.1 ∧ FrobAt v u τ.2) ∧
      l.prod = (σ.restrictNormal E, σ.restrictNormal F) := by
  let N := E ⊔ F
  have : NumberField N := NumberField.of_module_finite K _
  have : IsGalois K N := {}
  have i : E ≤ N := le_sup_left
  have j : F ≤ N := le_sup_right
  let r := (restrictContained i).prod (restrictContained j)
  obtain ⟨l, hl, hprod⟩ := exists_prime_norm_frobenius_prod S hS (σ.restrictNormal N)
  refine ⟨l.map r, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨v, w, hv, hp, hf⟩ := hl ρ hρ
    have lift {M : IntermediateField K ℂ} [NumberField M] [Normal K M] (h : M ≤ N) :
        ∃ u : Place M, FrobAt v u (restrictContained h ρ) :=
      hf.comap (inclusion h) fun x => Subtype.ext (restrictContained_apply_coe h ρ x)
    obtain ⟨wE, hE⟩ := lift i
    obtain ⟨wF, hF⟩ := lift j
    exact ⟨v, wE, wF, hv, hp, hE, hF⟩
  · have res {M : IntermediateField K ℂ} [Normal K M] (h : M ≤ N) :
        restrictContained h (σ.restrictNormal N) = σ.restrictNormal M := by
      refine AlgEquiv.ext fun x => Subtype.ext ?_
      rw [restrictContained_apply_coe, AlgEquiv.restrictNormal_apply, AlgEquiv.restrictNormal_apply]
      rfl
    rw [← map_list_prod, hprod]
    exact Prod.ext (res i) (res j)

#print axioms ray_generate_prime_norm_le
#print axioms ray_generate_prime_norm
#print axioms FrobAt.comap
#print axioms frobenius_generate_prime_norm
#print axioms frobenius_generate_prime_norm_monoid
#print axioms exists_prime_norm_frobenius_prod
#print axioms exists_prime_norm_frobenius_prod_pair

end TorsionFields.Geometry
