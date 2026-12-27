import Research.InverseDensity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.LocalRing.Quotient

/-! Comparison of inverse-point actions and generic jets in a complete residue disk.
The topology is expressed by congruences, with no choice of a topology on a stalk.
We use the contraction of the powers at the section, so no primaryness of their
ordinary counterparts, or reducedness of the entire disk, is needed. -/
namespace TorsionFields.Rigidity.InverseSpectrum
open Filter IsLocalRing PrimeSpectrum

variable {R : Type*} [CommRing R] {ι : Type*} {l : Filter ι} {u : ι → R →+* R}
  {z : PrimeSpectrum R}

/-- The kernel of restriction to the generic jet of order `< j`. -/
noncomputable def genericJetIdeal (z : PrimeSpectrum R) (j : ℕ) : Ideal R :=
  ((maximalIdeal (Localization.AtPrime z.asIdeal)) ^ j).comap
    (algebraMap R (Localization.AtPrime z.asIdeal))

/-- Equivalently this is the saturation of the ordinary power away from the section prime. -/
theorem genericJetIdeal_eq (z : PrimeSpectrum R) (j : ℕ) :
    genericJetIdeal z j = ((z.asIdeal ^ j).map (algebraMap R (Localization.AtPrime z.asIdeal))).comap
      (algebraMap R (Localization.AtPrime z.asIdeal)) := by
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  rfl

theorem iInf_genericJetIdeal [IsNoetherianRing R] (z : PrimeSpectrum R) :
    (⨅ j : ℕ, genericJetIdeal z j) = RingHom.ker (algebraMap R (Localization.AtPrime z.asIdeal)) := by
  unfold genericJetIdeal
  rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',
    RingHom.ker_eq_comap_bot]

/-- Fixing a geometric evaluation, not just stabilizing its kernel, gives the
congruence on functions used in inverse-point comparison. -/
theorem fixes_mod_prime_iff {A : Type*} [CommRing A] (e : R →+* A)
    {P : PrimeSpectrum R} (he : RingHom.ker e = P.asIdeal) (v : R →+* R) :
    (∀ a, v a - a ∈ P.asIdeal) ↔ e.comp v = e := by
  rw [← he, RingHom.ext_iff]
  simp only [RingHom.mem_ker, map_sub, sub_eq_zero, RingHom.comp_apply]

variable [IsLocalRing R]

/-- Convergence to the identity on the integral images of the generic jets.
At fixed jet order and precision the tail works for *all* disk functions at once. -/
def JetsTendstoId (z : PrimeSpectrum R) (l : Filter ι) (u : ι → R →+* R) : Prop :=
  ∀ j k : ℕ, ∀ᶠ i in l, ∀ a, u i a - a ∈ genericJetIdeal z j ⊔ maximalIdeal R ^ k

omit [IsLocalRing R] in
private lemma close_mem_sup {x y : R} {I J : Ideal R} (hx : x ∈ I ⊔ J) (h : x - y ∈ J) :
    y ∈ I ⊔ J := by
  simpa only [sub_sub_cancel] using (I ⊔ J).sub_mem hx (Submodule.mem_sup_right h)

variable [IsNoetherianRing R]

/-- Every ideal is closed: apply Krull intersection in the quotient. -/
private lemma mem_of_mem_mod_all {x : R} (I : Ideal R)
    (h : ∀ n : ℕ, x ∈ I ⊔ maximalIdeal R ^ n) : x ∈ I := by
  by_cases ht : I = ⊤
  · simp [ht]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ I))
    Ideal.IsPrime.ne_top']
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  have hn := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (h n)
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at hn
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) n hn

variable [Finite (ResidueField R)]

/-- For a section with finite special fiber, one can equally well use the
uniformizer-adic topology on every finite-order jet. -/
theorem jetsTendstoId_iff_pi_adic {π : R} (hπ : π ∈ maximalIdeal R)
    [Finite (R ⧸ (z.asIdeal ⊔ Ideal.span {π}))] :
    JetsTendstoId z l u ↔ ∀ j k : ℕ, ∀ᶠ i in l, ∀ a,
      u i a - a ∈ genericJetIdeal z j ⊔ Ideal.span {π ^ k} := by
  constructor
  · intro h j k
    obtain ⟨N, hN⟩ := (finite_quotient_iff (I := z.asIdeal ⊔ Ideal.span {π})).mp inferInstance
    have hpow : z.asIdeal ^ j ≤ genericJetIdeal z j := by
      rw [genericJetIdeal_eq]
      exact Ideal.le_comap_map
    have hle : maximalIdeal R ^ (N * (j + k)) ≤ genericJetIdeal z j ⊔ Ideal.span {π ^ k} := by
      rw [pow_mul, ← Ideal.span_singleton_pow]
      exact (Ideal.pow_right_mono hN _).trans
        (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup_right hpow _))
    exact (h j (N * (j + k))).mono fun _ hi a => sup_le le_sup_left hle (hi a)
  · intro h j k
    have hle : Ideal.span {π ^ k} ≤ maximalIdeal R ^ k :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ k)
    exact (h j k).mono fun _ hi a => sup_le_sup_left hle _ (hi a)

/-- Even locality is automatic here: the kernel of reduction after an endomorphism
has finite quotient and is prime, so contains the maximal ideal. -/
private lemma map_pow_le (v : R →+* R) (k : ℕ) :
    (maximalIdeal R ^ k).map v ≤ maximalIdeal R ^ k := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ?_) k
  let g := (residue R).comp v
  have hfin : Finite (R ⧸ RingHom.ker g) := Finite.of_injective _ g.kerLift_injective
  obtain ⟨n, hn⟩ := finite_quotient_iff.mp hfin
  intro a ha
  have h := RingHom.mem_ker.mp (hn (Ideal.pow_mem_pow ha n))
  rw [map_pow] at h
  apply (residue_eq_zero_iff (v a)).mp
  by_contra hne
  exact pow_ne_zero n hne h

/-- Pointwise congruences at a fixed precision become uniform by testing one
representative of each class in the finite maximal-adic quotient. -/
private lemma eventually_uniform (I : Ideal R) (k : ℕ)
    (h : ∀ a, ∀ᶠ i in l, u i a - a ∈ I ⊔ maximalIdeal R ^ k) :
    ∀ᶠ i in l, ∀ a, u i a - a ∈ I ⊔ maximalIdeal R ^ k := by
  obtain ⟨r, hr⟩ := (Ideal.Quotient.mk_surjective (I := maximalIdeal R ^ k)).hasRightInverse
  have ht : ∀ᶠ i in l, ∀ q, u i (r q) - r q ∈ I ⊔ maximalIdeal R ^ k :=
    eventually_all.mpr fun q => h (r q)
  refine ht.mono fun i hi a => ?_
  let q := Ideal.Quotient.mk (maximalIdeal R ^ k) a
  have ha : r q - a ∈ maximalIdeal R ^ k := Ideal.Quotient.eq.mp (hr q)
  apply close_mem_sup (hi q)
  rw [sub_sub_sub_comm, ← map_sub]
  exact (maximalIdeal R ^ k).sub_mem (map_pow_le (u i) k (Ideal.mem_map_of_mem _ ha)) ha

theorem jetsTendstoId_iff_pointwise :
    JetsTendstoId z l u ↔ ∀ j k : ℕ, ∀ a, ∀ᶠ i in l,
      u i a - a ∈ genericJetIdeal z j ⊔ maximalIdeal R ^ k :=
  ⟨fun h j k a => (h j k).mono fun _ hi => hi a,
    fun h j k => eventually_uniform _ _ (h j k)⟩

variable [IsPrecomplete (maximalIdeal R) R]

/-- Each finite quotient selects a unique residue of an ultrafilter. Simultaneous
membership for two precisions makes representatives Cauchy. -/
private lemma exists_adic_limit (U : Ultrafilter ι) (d : ι → R) :
    ∃ x : R, ∀ n : ℕ, ∀ᶠ i in U, d i - x ∈ maximalIdeal R ^ n := by
  have aux (n : ℕ) : ∃ a : R, ∀ᶠ i in U, d i - a ∈ maximalIdeal R ^ n := by
    obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ i in U, Ideal.Quotient.mk (maximalIdeal R ^ n) (d i) = q :=
      Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, hq.mono fun _ hi => Ideal.Quotient.eq.mp hi⟩
  choose a ha using aux
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := maximalIdeal R) a (by
    intro m n h
    obtain ⟨i, hm, hn⟩ := ((ha m).and (ha n)).exists
    simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_sub_sub_cancel_left] using
      (maximalIdeal R ^ m).sub_mem (Ideal.pow_le_pow_right h hn) hm)
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hx
  refine ⟨x, fun n => (ha n).mono fun _ hi => ?_⟩
  simpa only [sub_add_sub_cancel] using (maximalIdeal R ^ n).add_mem hi (hx n)

/-- Finite tests for an arbitrary intersection of ideals. At any output precision
only finitely many of the ideals need be tested, and even there only to finite
precision. No countability or nesting of the family is required. -/
theorem finite_tests_for_iInf {B : Type*} (I : B → Ideal R) (n : ℕ) :
    ∃ (s : Finset B) (k : ℕ), ∀ x : R, (∀ b ∈ s, x ∈ I b ⊔ maximalIdeal R ^ k) →
      x ∈ (⨅ b, I b) ⊔ maximalIdeal R ^ n := by
  classical
  by_contra h
  have bad (t : Finset B × ℕ) : ∃ x : R, (∀ b ∈ t.1, x ∈ I b ⊔ maximalIdeal R ^ t.2) ∧
      x ∉ (⨅ b, I b) ⊔ maximalIdeal R ^ n := by
    by_contra! h'
    exact h ⟨t.1, t.2, h'⟩
  choose d hd hn using bad
  let U := Ultrafilter.of (atTop : Filter (Finset B × ℕ))
  obtain ⟨x, hx⟩ := exists_adic_limit U d
  have hI : x ∈ ⨅ b, I b := by
    refine (Submodule.mem_iInf _).mpr fun b => mem_of_mem_mod_all _ fun k => ?_
    have ht : ∀ᶠ t in U, (({b}, k) : Finset B × ℕ) ≤ t :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨t, hxt, hb, hkt⟩ := ((hx k).and ht).exists
    exact close_mem_sup (sup_le_sup_left (Ideal.pow_le_pow_right hkt) (I b)
      (hd t b (Finset.singleton_subset_iff.mp hb))) hxt
  obtain ⟨t, ht⟩ := (hx n).exists
  exact hn t (Submodule.mem_sup.mpr ⟨x, hI, d t - x, ht, add_sub_cancel ..⟩)

/-- Simultaneous control of the pullbacks of all functions, from pointwise tests
on the quotients by the individual ideals. -/
theorem eventually_uniform_iInf {B : Type*} (I : B → Ideal R)
    (h : ∀ b k, ∀ a, ∀ᶠ i in l, u i a - a ∈ I b ⊔ maximalIdeal R ^ (k : ℕ)) (n : ℕ) :
    ∀ᶠ i in l, ∀ a, u i a - a ∈ (⨅ b, I b) ⊔ maximalIdeal R ^ n := by
  obtain ⟨s, k, hs⟩ := finite_tests_for_iInf I n
  refine eventually_uniform _ _ fun a => ?_
  have ht : ∀ᶠ i in l, ∀ b ∈ s, u i a - a ∈ I b ⊔ maximalIdeal R ^ k :=
    (eventually_all_finset s).mpr fun b _ => h b k a
  exact ht.mono fun _ hi => hs _ hi

/-- The generic jets detect the disk action precisely modulo the kernel of
localization at the section, including when the disk has several components. -/
theorem jetsTendstoId_iff_mod_ker :
    JetsTendstoId z l u ↔ ∀ k : ℕ, ∀ᶠ i in l, ∀ a, u i a - a ∈
      RingHom.ker (algebraMap R (Localization.AtPrime z.asIdeal)) ⊔ maximalIdeal R ^ k := by
  rw [← iInf_genericJetIdeal]
  exact ⟨fun h => eventually_uniform_iInf _ (jetsTendstoId_iff_pointwise.mp h),
    fun h j k => (h k).mono fun _ hi a =>
      sup_le_sup_right (iInf_le (genericJetIdeal z) j) _ (hi a)⟩

/-- Pointwise eventual agreement on each separate evaluation suffices. The tail
in the hypothesis may depend both on the point and on the function. -/
theorem jetsTendstoId_of_fixing {S : Set (PrimeSpectrum R)}
    (hd : (vanishingIdeal S).map (algebraMap R (Localization.AtPrime z.asIdeal)) = ⊥)
    (h : ∀ P ∈ S, ∀ a, ∀ᶠ i in l, u i a - a ∈ P.asIdeal) : JetsTendstoId z l u := by
  have hle : (⨅ P : S, P.val.asIdeal) ≤ RingHom.ker (algebraMap R (Localization.AtPrime z.asIdeal)) := by
    rw [iInf_subtype]
    exact (Ideal.map_eq_bot_iff_le_ker _).mp hd
  refine jetsTendstoId_iff_mod_ker.mpr fun k => ?_
  have ht := eventually_uniform_iInf (l := l) (u := u) (fun P : S => P.val.asIdeal)
    (fun P _ a => (h P P.property a).mono fun _ hi => Submodule.mem_sup_left hi) k
  exact ht.mono fun _ hi a => sup_le_sup_right hle _ (hi a)

/-- Inverse-point comparison for a Frobenius lift. Density here is a conclusion
of `frobenius_inverse_density`, not an assumption about the inverse orbit. -/
theorem frobenius_inverse_jets {f : R →+* R} {π : R} {Q : ℕ}
    [IsDomain (Localization.AtPrime z.asIdeal)] (hf : f.Finite) (hinj : Function.Injective f)
    (hπ : π ∈ maximalIdeal R) (hfix : f π = π) (hQ : 1 < Q)
    (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {π}) (hz : π ∉ z.asIdeal)
    (hsection : comap f z = z) (he : EtaleAt f z)
    (h : ∀ P ∈ inverseOrbit f z, ∀ a, ∀ᶠ i in l, u i a - a ∈ P.asIdeal) :
    JetsTendstoId z l u :=
  jetsTendstoId_of_fixing (frobenius_inverse_density hf hinj hπ hfix hQ hF hz hsection he) h

/-- On a domain the generic jets and the maximal-adic action carry exactly the
same convergence information, without any Frobenius or étaleness hypothesis. -/
theorem jetsTendstoId_iff_adic [IsDomain R] :
    JetsTendstoId z l u ↔ ∀ k : ℕ, ∀ᶠ i in l, ∀ a, u i a - a ∈ maximalIdeal R ^ k := by
  have hinj := IsLocalization.injective (Localization.AtPrime z.asIdeal)
    z.asIdeal.primeCompl_le_nonZeroDivisors
  simp only [jetsTendstoId_iff_mod_ker, (RingHom.injective_iff_ker_eq_bot _).mp hinj, bot_sup_eq]

variable [IsDomain R] {A : Type*} [CommRing A] [IsLocalRing A]

/-- Every local evaluation in the residue disk converges adically. -/
theorem JetsTendstoId.eval (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e] (k : ℕ) :
    ∀ᶠ i in l, ∀ a, e (u i a) - e a ∈ maximalIdeal A ^ k := by
  refine ((jetsTendstoId_iff_adic.mp h) k).mono fun _ hi a => ?_
  have ha := Ideal.mem_map_of_mem e (hi a)
  rw [map_sub, Ideal.map_pow] at ha
  exact Ideal.pow_right_mono (map_maximalIdeal_le e) k ha

/-- Even a frequently recurring value on one function has to be its original value. -/
theorem JetsTendstoId.eval_eq_of_frequently [IsHausdorff (maximalIdeal A) A]
    (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e] {a : R} {b : A}
    (hb : ∃ᶠ i in l, e (u i a) = b) : b = e a := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)]
  intro k
  obtain ⟨i, hi, hk⟩ := (hb.and_eventually (h.eval e k)).exists
  simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, hi] using hk a

/-- An eventually constant image of an integral point is that point itself. -/
theorem JetsTendstoId.eq_of_eventually_constant [l.NeBot] [IsHausdorff (maximalIdeal A) A]
    (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e] {e' : R →+* A}
    (he : ∀ᶠ i in l, e.comp (u i) = e') : e' = e := by
  ext a
  exact h.eval_eq_of_frequently e (he.mono fun _ hi => DFunLike.congr_fun hi a).frequently

#print axioms finite_tests_for_iInf
#print axioms jetsTendstoId_iff_pi_adic
#print axioms frobenius_inverse_jets
#print axioms jetsTendstoId_iff_adic
#print axioms JetsTendstoId.eval
#print axioms JetsTendstoId.eq_of_eventually_constant
end TorsionFields.Rigidity.InverseSpectrum
