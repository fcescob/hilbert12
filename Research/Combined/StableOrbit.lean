import Research.Combined.RayResidue
import Research.Geometry.PrimeOneFrob
import Universal.FixedField

/-! Simultaneous orbit recovery. No prime in a prescribed class is required: prime-norm
words generate every auxiliary ray group after arbitrarily many primes have been omitted. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Polynomial IntermediateField
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {z : ℂ}
    {m n : Modulus K}

omit [NumberField K] in
lemma root_finite (hz : IsAlgebraic K z) : {y | RootOf K z y}.Finite := by
  obtain ⟨f,hf,h⟩ := hz
  refine (f.aroots ℂ).toFinset.finite_toSet.subset fun y hy => ?_
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hf,hy f h⟩)

omit [NumberField K] in
lemma root_move (z : ℂ) (σ : Gal(ℂ/K)) : RootOf K z (σ z) := by
  intro f hf
  rw [aeval_algHom_apply, hf, map_zero]

private lemma poly_mem (hz : z ∈ ray n) (f : K[X]) : aeval z f ∈ ray n := by
  have h : Algebra.adjoin K ({z} : Set ℂ) ≤ (ray n).toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h ⟨f,rfl⟩

private lemma poly_conj (hz : z ∈ ray n) (σ : Gal(ℂ/K)) : ∃ f : K[X], aeval z f = σ z := by
  have ha : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : ray n)).algHom (ray n).val
  have hx : σ z ∈ K⟮z⟯ := (mem_iff_fixed_complex _ (ha.algHom σ.toAlgHom)).mpr fun τ h =>
    (commute_of_mem_abelian (ray n) hz τ σ).trans (congrArg σ (h z (mem_adjoin_simple_self K z)))
  change σ z ∈ K⟮z⟯.toSubalgebra at hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ha, Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

/-- A compact certificate on a finite auxiliary layer. It is not part of the recipe. -/
private def Accurate (n : Modulus K) (z : ℂ) (B : ℕ) : Prop :=
  ∀ P : PrimeTo n, P.val.absNorm.Prime → B < P.val.absNorm →
    ∀ τ : Gal(ℂ/K), Ray.classOf n τ = idealClass n P →
    ∀ x ∈ ray n, RootOf K z x → ∀ y ∈ ray n, RootOf K z y →
      (SmallAt P.val (y - x^P.val.absNorm) ↔ τ x = y)

private lemma accurate (hz : z ∈ ray n) : ∃ B, Accurate n z B := by
  have ha : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩ : ray n)).algHom (ray n).val
  let T := {y | RootOf K z y} ∩ (ray n : Set ℂ)
  obtain ⟨B,h⟩ := ray_residue (cft K) n T ((root_finite ha).inter_of_left _)
    (fun _ hw => hw.2)
  refine ⟨B,fun P hp hb τ he x hx hr y hy hs => ?_⟩
  refine (h P hp hb x ⟨hr,hx⟩ y ⟨hs,hy⟩).trans ?_
  change ((cft K).artinEquiv n (idealClass n P) (⟨x,hx⟩ : ray n) : ℂ) = y ↔ _
  rw [← he, Ray.artin_classOf, AlgEquiv.restrictNormal_apply]

omit [Algebra K ℂ] in
private lemma larger_prime (m : Modulus K) {P : Ideal (𝓞 K)} (hp : P.absNorm.Prime)
    (h : m.finite.absNorm < P.absNorm) : P ∈ PrimeTo m := by
  have hP := mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero
  have hm := (Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp)).isMaximal hP
  refine ⟨hP,?_⟩
  by_contra ht
  have hle : m.finite ≤ P := le_sup_right.trans (hm.eq_of_le ht le_sup_left).ge
  exact (not_le_of_gt h) (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    m.finite_ne_bot)) (Ideal.absNorm_dvd_absNorm_of_le hle))

omit [Algebra K ℂ] in
private lemma avoid_small (n : Modulus K) (B : ℕ) :
    ∃ r : Modulus K, n.Divides r ∧ ∀ P : PrimeTo r, P.val.absNorm.Prime → B < P.val.absNorm := by
  let I := Ideal.span {(B.factorial : 𝓞 K)}
  have he : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr B.factorial_ne_zero)
  refine ⟨⟨n.finite*I,mul_ne_zero n.finite_ne_bot he,n.realPlaces⟩,
    ⟨Ideal.mul_le_left,Finset.Subset.refl _⟩,fun P hp => ?_⟩
  by_contra! h
  have hd : (P.val.absNorm : 𝓞 K) ∣ (B.factorial : 𝓞 K) :=
    Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos h)
  have hI : I ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr
    (P.val.mem_of_dvd hd P.val.absNorm_mem)
  have htop : P.val = ⊤ := (sup_eq_left.mpr (Ideal.mul_le_right.trans hI)).symm.trans P.property.2
  exact hp.ne_one (Ideal.absNorm_eq_one_iff.mpr htop)

omit [Algebra K ℂ] in
lemma sameRay_iff (a b : PrimeTo m) :
    SameRay m a.val b.val ↔ idealClass m a = idealClass m b := by
  constructor
  · rintro ⟨c,d,hc,hd,h⟩
    rwa [Subtype.ext hc,Subtype.ext hd] at h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

private lemma path_sound (h : m.Divides n) (hz : z ∈ ray n) {B : ℕ} (ht : Accurate n z B)
    {w : Node K} (hw : Relation.ReflTransGen (Step m z (max B n.finite.absNorm)) (1,X) w) :
    ∃ σ : Gal(ℂ/K), ∃ a : PrimeTo m,
      a.val = w.1 ∧ Ray.classOf m σ = idealClass m a ∧ σ z = aeval z w.2 := by
  induction hw with
  | refl => exact ⟨1,1,rfl,by rw [map_one,map_one],by simp⟩
  | @tail u w _ hu ih =>
    obtain ⟨σ,a,ha,hs,he⟩ := ih
    obtain ⟨hx,hy,P,hp,hb,hc,hd⟩ := hu
    obtain ⟨hb,hl⟩ := max_lt_iff.mp hb
    let Q : PrimeTo n := ⟨P.val,larger_prime n hp hl⟩
    obtain ⟨τ,hτ⟩ := Ray.classOf_surjective n (idealClass n Q)
    have heq : τ (aeval z u.2) = aeval z w.2 :=
      (ht Q hp hb τ hτ _ (poly_mem hz _) hx _ (poly_mem hz _) hy).mp hd
    obtain ⟨c,d,h₁,h₂,hcd⟩ := hc
    have hv : c = P * a := Subtype.ext (h₁.trans (congrArg (P.val * ·) ha.symm))
    refine ⟨τ * σ,d,h₂,?_,by rw [AlgEquiv.mul_apply, he, heq]⟩
    rw [map_mul,hs,← hcd,hv,map_mul,← Ray.classOf_map h τ,hτ,rayClassMap_idealClass]
    rfl

private lemma path_complete (h : m.Divides n) (hz : z ∈ ray n) {B : ℕ} (ht : Accurate n z B)
    (bound : ℕ) (σ : Gal(ℂ/K)) :
    ∃ w : Node K, Relation.ReflTransGen (Step m z bound) (1,X) w ∧
      ∃ a : PrimeTo m, w.1 = a.val ∧ idealClass m a = Ray.classOf m σ ∧ aeval z w.2 = σ z := by
  obtain ⟨r,hr,havoid⟩ := avoid_small n (max B bound)
  have : Finite (RayClass r) := Finite.of_injective _ ((cft K).artinEquiv r).injective
  have gen : Submonoid.closure (idealClass r '' {P : PrimeTo r | P.val.IsPrime ∧ P.val.absNorm.Prime}) = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, Geometry.ray_generate_prime_norm]
    rfl
  have hg := gen.ge (Submonoid.mem_top (Ray.classOf r σ))
  let Reach (c : RayClass r) := ∃ τ : Gal(ℂ/K), Ray.classOf r τ = c ∧
    ∃ w : Node K, Relation.ReflTransGen (Step m z bound) (1,X) w ∧
      ∃ a : PrimeTo m, w.1 = a.val ∧ idealClass m a = Ray.classOf m τ ∧ aeval z w.2 = τ z
  have all : Reach (Ray.classOf r σ) := by
    generalize Ray.classOf r σ = target at hg ⊢
    induction hg using Submonoid.closure_induction_left with
    | one => exact ⟨1,map_one _,(1,X),.refl,1,rfl,by rw [map_one,map_one],by simp⟩
    | mul_left c hc g _ ih =>
      obtain ⟨P,⟨_,hp⟩,rfl⟩ := hc
      obtain ⟨τ,he,u,hu,a,ha,hc,hy⟩ := ih
      obtain ⟨δ,hδ⟩ := Ray.classOf_surjective r (idealClass r P)
      obtain ⟨f,hf⟩ := poly_conj hz (δ*τ)
      let Q := primeToMap hr P
      let W := primeToMap h Q
      have hd : Ray.classOf n δ = idealClass n Q := by
        rw [← Ray.classOf_map hr δ,hδ,rayClassMap_idealClass]
      have hw : Ray.classOf m δ = idealClass m W := by
        rw [← Ray.classOf_map h δ,hd,rayClassMap_idealClass]
      refine ⟨δ*τ,by rw [map_mul,he,hδ], ((W*a).val,f),hu.tail ?_,W*a,rfl,?_,hf⟩
      · obtain ⟨hb,hl⟩ := max_lt_iff.mp (havoid P hp)
        have htau : RootOf K z (aeval z u.2) := hy.symm ▸ root_move z τ
        have hdτ : RootOf K z (aeval z f) := hf.symm ▸ root_move z (δ*τ)
        refine ⟨htau,hdτ,W,hp,hl,⟨W*a,W*a,congrArg (W.val * ·) ha.symm,rfl,rfl⟩,?_⟩
        exact (ht Q hp hb δ hd _ (poly_mem hz _) htau _ (poly_mem hz _) hdτ).mpr
          (by rw [hy,hf,AlgEquiv.mul_apply])
      · rw [map_mul,hc,map_mul,hw]
  obtain ⟨τ,ht',w,hw,a,ha,hc,hy⟩ := all
  have en : Ray.classOf n τ = Ray.classOf n σ := by
    rw [← Ray.classOf_map hr τ,ht',Ray.classOf_map]
  have em : Ray.classOf m τ = Ray.classOf m σ := by
    rw [← Ray.classOf_map h τ,en,Ray.classOf_map]
  refine ⟨w,hw,a,ha,hc.trans em,hy.trans ?_⟩
  have he := congrArg ((cft K).artinEquiv n) en
  rw [Ray.artin_classOf, Ray.artin_classOf] at he
  exact (AlgEquiv.restrictNormal_apply (ray n) τ ⟨z,hz⟩).symm.trans
    ((congrArg (fun g : Gal(ray n/K) => (g ⟨z,hz⟩ : ℂ)) he).trans
      (AlgEquiv.restrictNormal_apply (ray n) σ ⟨z,hz⟩))

/-- Conjugates over the prescribed ray class, computed using only the input,
base polynomials and residue tests at integral ideals of prime norm. -/
theorem hit_iff (hz : z ∈ KAb K) (A : PrimeTo m) (y : ℂ) :
    Hit m z A.val y ↔ ∃ σ : Gal(ℂ/K), Ray.classOf m σ = idealClass m A ∧ σ z = y := by
  obtain ⟨E,_,_,hE⟩ := mem_KAb.mp hz
  obtain ⟨l,hl⟩ := Ray.cofinal E
  let r : Modulus K := ⟨l.finite * m.finite,mul_ne_zero l.finite_ne_bot m.finite_ne_bot,
    l.realPlaces ∪ m.realPlaces⟩
  have h : m.Divides r := ⟨Ideal.mul_le_right,Finset.subset_union_right⟩
  have hlr : l.Divides r := ⟨Ideal.mul_le_left,Finset.subset_union_left⟩
  have hzr : z ∈ ray r := (cft K).rayField_mono_verified hlr (hl hE)
  obtain ⟨B,ht⟩ := accurate hzr
  constructor
  · intro hHit
    obtain ⟨w,hw,hc,he⟩ := hHit (max B r.finite.absNorm)
    obtain ⟨σ,a,ha,hs,hy⟩ := path_sound h hzr ht hw
    rw [← ha] at hc
    exact ⟨σ,hs.trans ((sameRay_iff a A).mp hc),hy.trans he⟩
  · rintro ⟨σ,hs,rfl⟩ b
    obtain ⟨w,hw,a,ha,hc,hy⟩ := path_complete h hzr ht b σ
    exact ⟨w,hw,⟨a,A,ha.symm,rfl,hc.trans hs⟩,hy⟩

end TorsionFields.Combined
