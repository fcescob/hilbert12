import Research.Geometry.JetLimits

/-! Passage from ordinary prime-power quotients to the completed local ring at a prime.
The comparison takes place before imposing any regularity on either local ring. -/
namespace TorsionFields.Geometry.Disk

open IsLocalRing PrimeSpectrum TorsionFields.Rigidity.InverseSpectrum

variable {R S : Type*} [CommRing R] [CommRing S]

section Quotients

variable {I : Ideal R} {J : Ideal S}

/-- The canonical map modulo corresponding powers. -/
noncomputable def quotientPowMap (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ) :
    R ⧸ I ^ n →+* S ⧸ J ^ n :=
  Ideal.quotientMap (J ^ n) f ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n))

@[simp] theorem quotientPowMap_mk (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ) (x : R) :
    quotientPowMap f h n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := rfl

private theorem approx_quotientPowMap {f : R →+* S} {h : I ≤ J.comap f} {n : ℕ}
    (hs : Function.Surjective (quotientPowMap f h n)) (y : S) : ∃ x, f x - y ∈ J ^ n := by
  obtain ⟨z, hz⟩ := hs (Ideal.Quotient.mk _ y)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, Ideal.Quotient.eq.mp hz⟩

open AdicCompletion in
private theorem factor_eval {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (evalₐ I n x) = evalₐ I m x := by
  obtain ⟨a, rfl⟩ := mk_surjective I R x
  rw [evalₐ_mk, evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hmn a

open AdicCompletion in
private noncomputable def liftPowSystem (e : ∀ n : ℕ, R ⧸ I ^ n ≃+* S ⧸ J ^ n)
    (he : ∀ {m n : ℕ} (h : m ≤ n) x,
      Ideal.Quotient.factorPow J h (e n x) = e m (Ideal.Quotient.factorPow I h x)) :
    {g : AdicCompletion I R →+* AdicCompletion J S //
      ∀ n x, evalₐ J n (g x) = e n (evalₐ I n x)} := by
  let F := fun n => (e n).toRingHom.comp (evalₐ I n).toRingHom
  have hF : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (F n) = F m :=
    fun h => RingHom.ext fun x => (he h _).trans (congrArg _ (factor_eval h x))
  exact ⟨liftRingHom J F hF, evalₐ_liftRingHom J F hF⟩

/-- A bijection at every order identifies the inverse limits as rings. -/
noncomputable def adicCompletionEquivOfQuotientPowMap (f : R →+* S) (h : I ≤ J.comap f)
    (hb : ∀ n : ℕ, Function.Bijective (quotientPowMap f h n)) :
    AdicCompletion I R ≃+* AdicCompletion J S := by
  let e := fun n => RingEquiv.ofBijective (quotientPowMap f h n) (hb n)
  have he : ∀ {m n : ℕ} (h : m ≤ n) x,
      Ideal.Quotient.factorPow J h (e n x) = e m (Ideal.Quotient.factorPow I h x) := by
    intro m n hmn x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have he' : ∀ {m n : ℕ} (h : m ≤ n) y,
      Ideal.Quotient.factorPow I h ((e n).symm y) = (e m).symm (Ideal.Quotient.factorPow J h y) := by
    intro m n hmn y
    apply (e m).injective
    rw [← he hmn, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let a := liftPowSystem e he
  let b := liftPowSystem (fun n => (e n).symm) he'
  refine RingEquiv.ofRingHom a.val b.val
    (RingHom.ext fun y => AdicCompletion.ext_evalₐ fun n => ?_)
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_)
  · rw [RingHom.comp_apply, a.property, b.property, RingEquiv.apply_symm_apply, RingHom.id_apply]
  · rw [RingHom.comp_apply, b.property, a.property, RingEquiv.symm_apply_apply, RingHom.id_apply]

end Quotients

section Prime

variable (f : R →+* S) (q : PrimeSpectrum R) (q' : PrimeSpectrum S)
  (h : q.asIdeal = q'.asIdeal.comap f)

private theorem approx_primeCompl {n : ℕ}
    (hs : Function.Surjective (quotientPowMap f h.le n)) {s : S}
    (hs' : s ∈ q'.asIdeal.primeCompl) :
    ∃ r ∈ q.asIdeal.primeCompl, f r - s ∈ q'.asIdeal ^ n := by
  by_cases hn : n = 0
  · exact ⟨1, one_mem _, by simp [hn]⟩
  obtain ⟨r, hr⟩ := approx_quotientPowMap hs s
  refine ⟨r, Ideal.mem_primeCompl_iff.mpr fun hr' => ?_, hr⟩
  rw [h, Ideal.mem_comap] at hr'
  exact hs' ((q'.asIdeal.sub_mem_iff_right hr').mp (Ideal.pow_le_self hn hr))

theorem mem_genericJetIdeal_iff_exists (p : PrimeSpectrum R) (n : ℕ) (x : R) :
    x ∈ genericJetIdeal p n ↔ ∃ s ∈ p.asIdeal.primeCompl, s * x ∈ p.asIdeal ^ n := by
  rw [genericJetIdeal_eq, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl]

theorem pow_le_genericJetIdeal (p : PrimeSpectrum R) (n : ℕ) :
    p.asIdeal ^ n ≤ genericJetIdeal p n := by
  rw [genericJetIdeal_eq]
  exact Ideal.le_comap_map

/-- Clearing a denominator and lifting it modulo the same power identifies the
contractions of the localized powers. -/
theorem comap_genericJetIdeal_of_bijective (n : ℕ)
    (hb : Function.Bijective (quotientPowMap f h.le n)) :
    (genericJetIdeal q' n).comap f = genericJetIdeal q n := by
  ext x
  rw [Ideal.mem_comap, mem_genericJetIdeal_iff_exists, mem_genericJetIdeal_iff_exists]
  constructor
  · rintro ⟨s, hs, hsx⟩
    obtain ⟨r, hr, hrs⟩ := approx_primeCompl f q q' h hb.2 hs
    refine ⟨r, hr, Ideal.Quotient.eq_zero_iff_mem.mp (hb.1 ?_)⟩
    rw [quotientPowMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem, map_mul,
      ← (q'.asIdeal ^ n).sub_mem_iff_left hsx, ← sub_mul]
    exact Ideal.mul_mem_right _ _ hrs
  · rintro ⟨r, hr, hrx⟩
    have hr' : f r ∈ q'.asIdeal.primeCompl := by
      rwa [Ideal.mem_primeCompl_iff, ← Ideal.mem_comap, ← h, ← Ideal.mem_primeCompl_iff]
    refine ⟨f r, hr', ?_⟩
    rw [← map_mul]
    exact (Ideal.pow_right_mono h.le n).trans (Ideal.le_comap_pow f n) hrx

/-- When the prime extends, all its saturated powers extend as well. -/
theorem genericJetIdeal_of_bijective_of_map_eq (he : q.asIdeal.map f = q'.asIdeal) (n : ℕ)
    (hb : Function.Bijective (quotientPowMap f h.le n)) :
    genericJetIdeal q' n = (genericJetIdeal q n).map f := by
  have hc := comap_genericJetIdeal_of_bijective f q q' h n hb
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr hc.ge)
  intro y hy
  obtain ⟨x, hx⟩ := approx_quotientPowMap hb.2 y
  have hx' : x ∈ genericJetIdeal q n := by
    rw [← hc, Ideal.mem_comap, ← (genericJetIdeal q' n).sub_mem_iff_left hy]
    exact pow_le_genericJetIdeal q' n hx
  refine ((Ideal.map f (genericJetIdeal q n)).sub_mem_iff_right
    (Ideal.mem_map_of_mem f hx')).mp ?_
  apply Ideal.map_mono (pow_le_genericJetIdeal q n)
  rwa [Ideal.map_pow, he]

/-- Over a Noetherian local target, surjectivity modulo the square already
forces equality of the extended prime by Nakayama. -/
theorem map_asIdeal_of_surjective_sq [IsLocalRing S] [IsNoetherianRing S]
    (hs : Function.Surjective (quotientPowMap f h.le 2)) : q.asIdeal.map f = q'.asIdeal := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr h.le) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    ((le_maximalIdeal q'.isPrime.ne_top).trans (maximalIdeal_le_jacobson ⊥))
  rw [Ideal.smul_eq_mul, ← pow_two]
  intro y hy
  obtain ⟨x, hx⟩ := approx_quotientPowMap hs y
  have hx' : x ∈ q.asIdeal := by
    rw [h, Ideal.mem_comap, ← q'.asIdeal.sub_mem_iff_left hy]
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hx
  exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem f hx'))).mp
    (Submodule.mem_sup_right hx)

theorem genericJetIdeal_of_bijective [IsLocalRing S] [IsNoetherianRing S]
    (hb : ∀ n : ℕ, Function.Bijective (quotientPowMap f h.le n)) (n : ℕ) :
    genericJetIdeal q' n = (genericJetIdeal q n).map f :=
  genericJetIdeal_of_bijective_of_map_eq f q q' h
    (map_asIdeal_of_surjective_sq f q q' h (hb 2).2) n (hb n)

/-- Localizing a prime-power isomorphism: a lift of the numerator and a lift
of the denominator give a preimage, and contraction controls the kernel. -/
theorem bijective_localizedQuotientPowMap (n : ℕ)
    (hb : Function.Bijective (quotientPowMap f h.le n)) :
    Function.Bijective (quotientPowMap (Localization.localRingHom q.asIdeal q'.asIdeal f h)
      (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le _)) n) := by
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q.asIdeal.primeCompl x
    rw [RingHom.mem_ker, quotientPowMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Localization.localRingHom_mk', IsLocalization.mk'_mem_iff] at hz
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, IsLocalization.mk'_mem_iff]
    change r ∈ genericJetIdeal q n
    rw [← comap_genericJetIdeal_of_bijective f q q' h n hb]
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, t⟩, hz⟩ := IsLocalization.surj q'.asIdeal.primeCompl z
    obtain ⟨x, hx⟩ := approx_quotientPowMap hb.2 a
    obtain ⟨s, hs, hst⟩ := approx_primeCompl f q q' h hb.2 t.property
    let L := Localization.AtPrime q'.asIdeal
    let ρ := Ideal.Quotient.mk (maximalIdeal L ^ n)
    have he : ∀ {u v : S}, u - v ∈ q'.asIdeal ^ n →
        ρ (algebraMap S L u) = ρ (algebraMap S L v) := by
      intro u v huv
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact pow_le_genericJetIdeal q' n huv
    refine ⟨Ideal.Quotient.mk _ (IsLocalization.mk' _ x (⟨s, hs⟩ : q.asIdeal.primeCompl)), ?_⟩
    rw [quotientPowMap_mk, Localization.localRingHom_mk']
    apply ((IsLocalization.map_units L t).map ρ).mul_right_cancel
    rw [← map_mul ρ z, hz, ← he hst, ← map_mul, IsLocalization.mk'_spec]
    exact he hx

/-- Isomorphism of the two completed local rings, without a Noetherian hypothesis. -/
noncomputable def completedLocalizationEquiv
    (hb : ∀ n : ℕ, Function.Bijective (quotientPowMap f h.le n)) :
    AdicCompletion (maximalIdeal (Localization.AtPrime q.asIdeal)) (Localization.AtPrime q.asIdeal) ≃+*
    AdicCompletion (maximalIdeal (Localization.AtPrime q'.asIdeal))
      (Localization.AtPrime q'.asIdeal) :=
  adicCompletionEquivOfQuotientPowMap _ _ (fun n =>
    bijective_localizedQuotientPowMap f q q' h n (hb n))

/-- Separatedness of the target local ring is the only use of Noetherianity. -/
theorem isDomain_localization_of_bijective [IsNoetherianRing S]
    (hb : ∀ n : ℕ, Function.Bijective (quotientPowMap f h.le n))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime q.asIdeal))
      (Localization.AtPrime q.asIdeal))) : IsDomain (Localization.AtPrime q'.asIdeal) := by
  let e := completedLocalizationEquiv f q q' h hb
  let L := Localization.AtPrime q'.asIdeal
  exact Function.Injective.isDomain (e.symm.toRingHom.comp (algebraMap L _))
    (e.symm.injective.comp (AdicCompletion.of_injective (maximalIdeal L) L))

end Prime

#print axioms adicCompletionEquivOfQuotientPowMap
#print axioms genericJetIdeal_of_bijective
#print axioms completedLocalizationEquiv
#print axioms isDomain_localization_of_bijective

end TorsionFields.Geometry.Disk
