import Research.Geometry.CMCompareFrob
import Research.Geometry.CMFrobEstimate
import Research.Geometry.CMLieCompare
import Research.Geometry.CMSpreadLineFrobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Simultaneous Frobenius comparison and scalar bounds outside finitely many primes. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing Filter
open scoped Classical
set_option maxHeartbeats 1500000

open UniqueFactorizationMonoid in
/-- Outside the discriminant all the prime ideals dividing `(p)` have multiplicity
one. This supplies reducedness without any splitting or Galois assumption. -/
theorem reduced_prime_quotient_of_not_dvd_discr (E : Type) [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr E) :
    _root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) := by
  let P := Ideal.span {(p : ℤ)}
  let I := P.map (algebraMap ℤ (𝓞 E))
  have ei : I = Ideal.span {(p : 𝓞 E)} := by
    rw [show I = Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(p : ℤ)}) from rfl,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have ne : I ≠ ⊥ := by
    rw [ei, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have prime := Nat.prime_iff_prime_int.mp hp
  have unram := (not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) prime).mp hd
  have sq : Squarefree I := by
    rw [squarefree_iff_nodup_normalizedFactors ne, Multiset.nodup_iff_count_le_one]
    intro Q
    by_cases hQ : Q ∈ normalizedFactors I
    · have hq := Ideal.isPrime_of_prime (prime_of_normalized_factor Q hQ)
      have lo : Q.LiesOver P := by
        apply (Ideal.liesOver_span_iff hq.ne_top prime).mpr
        exact (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ))
          (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
      have := unram Q hq lo
      exact le_of_eq ((Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q ne).symm.trans
        (Q.ramificationIdx_eq_one ℤ))
    · rw [Multiset.count_eq_zero.mpr hQ]; exact Nat.zero_le _
  rw [← ei, ← Ideal.isRadical_iff_quotient_reduced]
  rintro x ⟨n, hn⟩
  have hdiv : I ∣ Ideal.span {x} ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hn
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp (sq.isRadical n _ hdiv))

theorem eventually_reduced_prime_quotient (E : Type) [Field E] [NumberField E] :
    ∀ᶠ p : ℕ in cofinite, p.Prime → _root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) := by
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (discr E).natAbs] with p big hp
  apply reduced_prime_quotient_of_not_dvd_discr E hp
  exact fun hd => big.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero E))
    (Int.natCast_dvd.mp hd))

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField L] in
/-- At a Frobenius place, a return of the field automorphism fixes every reduced
coefficient. The exponent need not be the residue degree itself. -/
theorem frobenius_fixed_of_baseAut {k : Type} [Field k] {p h : ℕ} [Fact p.Prime] [CharP k p]
    {σ : Gal(L/K)} (fix : σ ^ h = 1) {r : 𝓞 L →+* k}
    (frob : specMap (iterateFrobenius k p 1) ≫ specMap r = specMap r ≫ baseAut σ) :
    ∀ a : 𝓞 L, r a ^ (p ^ h) = r a := by
  have eq : specMap ((iterateFrobenius k p 1).comp r) =
      specMap (r.comp (RingOfIntegers.mapRingHom σ.toRingHom)) :=
    (ModelDescent.spMap_comp_eq (f := r) (g := iterateFrobenius k p 1) rfl).symm.trans
      (frob.trans (ModelDescent.spMap_comp_eq rfl))
  have act (a : 𝓞 L) : iterateFrobenius k p 1 (r a) = r (RingOfIntegers.mapRingHom σ.toRingHom a) :=
    congrArg (fun f : CommRingCat.of (𝓞 L) ⟶ CommRingCat.of k => f a) (Spec.map_injective eq)
  have iter (n : ℕ) (a : 𝓞 L) : iterateFrobenius k p n (r a) =
      r (RingOfIntegers.mapRingHom (σ ^ n).toRingHom a) := by
    induction n generalizing a with
    | zero => rw [pow_zero, iterateFrobenius_zero]; rfl
    | succ n ih =>
      rw [pow_succ, iterateFrobenius_add, RingHom.comp_apply, act, ih]
      rfl
  intro a
  rw [← iterateFrobenius_def, iter, fix]
  rfl

variable {E : Type} [Field E] [CMType E] {η : L →+* ℂ} {G : GoodModel E L η}

/-- On every prolongation of a good prime, the geometric line comes from the
residue field. All Frobenius powers fixing the residue coefficients have the
prescribed multiplier on that same line and commute with the model projection. -/
theorem GoodModel.HasGenericLine.eventually_special_line (line : G.HasGenericLine) :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
      ∃ M : LineBundle (G.special V).left G.ι,
        M.IsProjEmbedding (G.special V).hom ∧ M.picClass.ParallelogramLaw ∧
        ∀ h : ℕ, (∀ a : 𝓞 L, residue V (integerEmbedding V η a) ^ (p ^ h) =
          residue V (integerEmbedding V η a)) →
        ∃ (F : G.special V ⟶ G.special V) (_ : IsLinear (R := 𝓞 E) F)
          (π : (G.special V).left ⟶ (G.special V).left),
          F.left ≫ π = absFrobenius (l := p) h (G.special V) ∧
          M.picClass.pull F.left = p ^ h • M.picClass ∧
          F.left ≫ (G.specialProjection V).left =
            absFrobenius (l := p) h (G.special V) ≫ (G.specialProjection V).left := by
  obtain ⟨d, hd, lines⟩ := line.exists_residue_line
  have good : ∀ᶠ v : Place L in cofinite, v ∉ lineExceptional d hd :=
    (lineExceptional d hd).finite_toSet.eventually_cofinite_notMem
  filter_upwards [eventually_all_complex_valuations η good] with p allV
  intro prime V char
  obtain ⟨v, hv, ker⟩ := allV V
  obtain ⟨N, emb, par⟩ := lines v hv
  let r := (residue V).comp (integerEmbedding V η)
  have zero : ∀ x ∈ v.asIdeal, r x = 0 := by
    rw [← ker]
    exact fun _ hx => hx
  let i := Ideal.Quotient.lift v.asIdeal r zero
  have eq : i.comp (Ideal.Quotient.mk v.asIdeal) = r := Ideal.Quotient.lift_comp_mk _ _ _
  obtain ⟨u, hu, fac⟩ := ModelDescent.factor_linear_base_change (specMap i)
    (specMap (Ideal.Quotient.mk v.asIdeal)) (ModelDescent.spMap_comp_eq eq)
    (G.specialProjection_cartesian V)
  refine ⟨N.pull u.left, emb.of_isPullback hu.isPullback, ModelDescent.parallelogram_base_change hu par,
    fun h fixed => ?_⟩
  have hi (x : 𝓞 L ⧸ v.asIdeal) : i x ^ (p ^ h) = i x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show i (Ideal.Quotient.mk v.asIdeal a) = r a from RingHom.congr_fun eq a]
    exact fixed a
  obtain ⟨F, lin, π, _, fix, frob, pull⟩ := exists_residue_line_frobenius hu hi
  refine ⟨F, lin, π, frob, pull N emb, ?_⟩
  rw [← fac, ← frob, Category.assoc, ← Category.assoc π, fix]

private theorem smul_id_pow {S : Scheme.{0}} {R : Type} [CommRing R]
    (X : Over S) [AddObj X] [ModuleObj R X] (a : R) (h : ℕ) :
    End.of (a • 𝟙 X) ^ h = a ^ h • 𝟙 X := by
  induction h with
  | zero => rw [pow_zero, End.one_def, pow_zero, one_smul]
  | succ h ih =>
    rw [pow_succ', End.mul_def, ih]
    change (a ^ h • 𝟙 X) ≫ (a • 𝟙 X) = a ^ (h + 1) • 𝟙 X
    rw [ModuleObj.comp_smul, Category.comp_id, smul_smul, pow_succ']

/-- The comparison scalar at a Frobenius place and the scalar of the return
Frobenius. The exceptional primes are uniform in the prolongation, conjugating
automorphism and scalar return. -/
theorem Comparisons.eventually_compare_frobenius_estimate (C : Comparisons K G)
    (line : G.HasGenericLine) (h : ℕ) :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
      (σ : Gal(L/K)), σ ^ h = 1 →
      specMap (iterateFrobenius (ResidueField V) p 1) ≫
        specMap ((residue V).comp (integerEmbedding V η)) =
          specMap ((residue V).comp (integerEmbedding V η)) ≫ baseAut σ →
      ∀ bσ : 𝓞 E, End.of (C.back σ) ^ h = (bσ • 𝟙 G.A).left →
      ∃ α d : 𝓞 E, absFrobenius (l := p) 1 (G.special V) ≫ (G.specialProjection V).left ≫ C.back σ =
          (α • 𝟙 (G.special V)).left ≫ (G.specialProjection V).left ∧
        d ≠ 0 ∧ α ^ h = bσ * d ∧
        (∀ n : ℕ, n ≠ 0 → n.Coprime p → IsUnit (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 E)}) d)) ∧
        (∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h) := by
  filter_upwards [line.eventually_special_line, eventually_reduced_prime_quotient E] with p lines red
  intro prime V char σ fix frob bσ hb
  have := red prime.out
  have hq := G.specialProjection_cartesian V
  obtain ⟨M, emb, par, power⟩ := lines V
  obtain ⟨F', _, π, twist, pull, hF'⟩ := power h (frobenius_fixed_of_baseAut fix frob)
  obtain ⟨F, _, _, _, _, _, _, _, hF, _⟩ := C.exists_compare_frobenius σ hq frob
  obtain ⟨α, hα⟩ := G.special_centralizer V (p := p) emb par F
  obtain ⟨d, _, ne, unit, bound, ret⟩ := G.special_frobenius_estimate V emb par twist pull
  refine ⟨α, d, ?_, ne, ret α bσ ?_, unit, bound⟩
  · rw [← hF, hα]
  · have eq := C.compare_frobenius_pow_scalar σ hq hF hb hF'
    rw [hα, smul_id_pow, ModuleObj.comp_smul, Category.comp_id] at eq
    rw [IsLinear.smul_id_comp]
    exact eq

#print axioms reduced_prime_quotient_of_not_dvd_discr
#print axioms eventually_reduced_prime_quotient
#print axioms frobenius_fixed_of_baseAut
#print axioms GoodModel.HasGenericLine.eventually_special_line
#print axioms Comparisons.eventually_compare_frobenius_estimate
end TorsionFields.Geometry.CMModel
