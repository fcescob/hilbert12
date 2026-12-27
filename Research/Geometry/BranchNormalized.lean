import Research.Geometry.BranchAtPlace
import Research.Geometry.OrbitAction

/-! Simultaneous branch finiteness on the normalization of every invariant
horizontal subvariety of an actual proper model. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField VerticalBranch CoprimeLifting
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma exists_norm_power_avoiding (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 0 < N) :
    ∃ (v : Place K) (p e : ℕ), p.Prime ∧ p.Coprime N ∧ norm v = p^e := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (N+1)
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp h
  let P := Ideal.span {(p : ℤ)}
  have hn : P ≠ ⊥ := by simpa [P] using h.ne_zero
  have : P.IsMaximal := ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal hn
  obtain ⟨q,hq,hqv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  have : q.IsPrime := hq.isPrime
  let v : Place K := ⟨q,hq.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot hn q⟩
  have he : P.absNorm = p := by simp [P]
  refine ⟨v,p,q.inertiaDeg ℤ,h,h.coprime_iff_not_dvd.mpr (fun e => ?_),?_⟩
  · have := Nat.le_of_dvd hN e
    omega
  · have hh := Ideal.absNorm_pow_inertiaDeg P q
    rw [he] at hh
    exact hh.symm

namespace Model
variable (Y : Model K) {x : Y.geometricFiber L} {m : ℕ}
  (fix : ∀ a : Id K, Y.geometricEnd L (a^m) x = x)

abbrev normalComponent (x : Y.geometricFiber L) := normalVariety (pointClosure x)

/-- The action of an ideal on the normalized subvariety fixed by its m-th power. -/
def poweredMap (fix : ∀ a : Id K, Y.geometricEnd L (a^m) x = x) (a : Id K) :
    Y.normalComponent x ⟶ Y.normalComponent x := normalLift (onClosure (Y.geometricEnd L (a^m)) (fix a))

abbrev normalProjection (x : Y.geometricFiber L) : Y.normalComponent x ⟶ Y.geometricFiber L :=
  normalMap (pointClosure x) ≫ pointClosureι x

lemma normalMap_finite (x : Y.geometricFiber L) : IsFinite (normalMap (pointClosure x)) :=
  VerticalBranch.normalMap_finite _ (pointClosureι x ≫ pullback.snd Y.π (genericMap K L))

lemma normalProjection_finite (x : Y.geometricFiber L) : IsFinite (Y.normalProjection x) := by
  have := Y.normalMap_finite x
  unfold normalProjection
  infer_instance

instance poweredMap_dominant (a : Id K) : IsDominant (Y.poweredMap fix a) := normalLift_dominant _

instance poweredMap_finite [IsProper Y.π] (a : Id K) : IsFinite (Y.poweredMap fix a) := by
  have := Y.isFinite_geometricEnd L (a^m)
  have := Y.normalMap_finite x
  unfold poweredMap
  infer_instance

omit [NumberField L] in
@[reassoc]
lemma poweredMap_projection (a : Id K) : Y.poweredMap fix a ≫ Y.normalProjection x =
    Y.normalProjection x ≫ Y.geometricEnd L (a^m) := by
  rw [poweredMap,normalProjection,normalLift_normalMap_assoc,onClosure_ι,Category.assoc]

lemma poweredMap_ext {f g : Y.normalComponent x ⟶ Y.normalComponent x}
    [IsDominant f] (he : f ≫ Y.normalProjection x = g ≫ Y.normalProjection x) : f = g := by
  have := Y.normalMap_finite x
  rw [normalProjection,← Category.assoc,← Category.assoc,cancel_mono] at he
  exact normalMap_ext he

lemma poweredMap_one : Y.poweredMap fix 1 = 𝟙 _ := by
  apply Y.poweredMap_ext
  rw [Y.poweredMap_projection,one_pow,geometricEnd,Y.baseEnd_one,Category.comp_id,Category.id_comp]

lemma poweredMap_mul (a b : Id K) : Y.poweredMap fix (a*b) = Y.poweredMap fix b ≫ Y.poweredMap fix a := by
  apply Y.poweredMap_ext
  rw [Y.poweredMap_projection,Category.assoc (Y.poweredMap fix b),Y.poweredMap_projection,
    ← Category.assoc (Y.poweredMap fix b),Y.poweredMap_projection,mul_comm a b,mul_pow]
  simp only [geometricEnd,Y.baseEnd_mul,Category.assoc]

lemma poweredMap_pow (a : Id K) (r : ℕ) : Y.poweredMap fix (a^r) = (End.of (Y.poweredMap fix a))^r := by
  induction r with
  | zero => rw [pow_zero,Y.poweredMap_one,pow_zero,End.one_def]
  | succ r ih => rw [pow_succ,Y.poweredMap_mul,ih,pow_succ,End.mul_def]

variable [IsProper Y.π]

lemma poweredMap_degree_pos (a : Id K) : 0 < degree (Y.poweredMap fix a) := by
  rw [degree_eq_residueDegree_generic]
  exact residueDegree_pos _ _

lemma poweredMap_prime (hm : 0 < m) (v : Place K) :
    ∃ r d : ℕ, 0 < r ∧ degree (Y.poweredMap fix (primeId v ^ r)) = norm v ^ d ∧
      Expands (Y.poweredMap fix (primeId v ^ r)) := by
  obtain ⟨w,hw⟩ := exists_place_above L v
  let r := w.asIdeal.inertiaDeg (𝓞 K)
  have hr : 0 < r := Ideal.inertiaDeg_pos _ _
  have hex (a : Id K) (e : a^m = primeId v ^ (r*m)) :
      ∃ d : ℕ, degree (Y.poweredMap fix a) = norm v ^ d ∧ Expands (Y.poweredMap fix a) := by
    have H (b : Id K) (hb : Y.geometricEnd L b x = x) (eb : b = primeId v ^ (r*m)) :
        ∃ d : ℕ, degree (normalLift (onClosure (Y.geometricEnd L b) hb)) = norm v ^ d ∧
          Expands (normalLift (onClosure (Y.geometricEnd L b) hb)) := by
      subst b
      obtain ⟨⟨d,h⟩,he⟩ := Y.normalized_prime_expands w hw (Nat.mul_pos hr hm) (dvd_mul_right r m) hb
      exact ⟨_,h.trans (pow_mul _ _ _).symm,he⟩
    exact H _ (fix a) e
  obtain ⟨d,hd,he⟩ := hex (primeId v ^ r) (pow_mul _ _ _).symm
  exact ⟨r,d,hr,hd,he⟩

lemma poweredMap_degree_dvd (hm : 0 < m) (v : Place K) :
    ∃ p n : ℕ, p.Prime ∧ degree (Y.poweredMap fix (primeId v)) ∣ p ^ n := by
  obtain ⟨r,d,hr,he,_⟩ := Y.poweredMap_prime fix hm v
  obtain ⟨p,l,_,_,hp,hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hq' : norm v = p^l := hq
  simp only [Y.poweredMap_pow,degree_pow,hq',← pow_mul] at he
  exact ⟨p,l*d,hp,he ▸ dvd_pow_self _ hr.ne'⟩

lemma poweredMap_split (hm : 0 < m) (a : Id K) (p : ℕ) (hp : p.Prime) :
    ∃ b c : Id K, a = b*c ∧ (∃ n : ℕ, degree (Y.poweredMap fix b) ∣ p^n) ∧
      (degree (Y.poweredMap fix c)).Coprime p := by
  induction a using Id.induction with
  | one =>
    exact ⟨1,1,by simp,⟨0,by simp only [Y.poweredMap_one,degree_id,one_dvd]⟩,
      by simp only [Y.poweredMap_one,degree_id]; exact Nat.coprime_one_left p⟩
  | step a v ih =>
    obtain ⟨b,c,rfl,⟨n,hn⟩,hc⟩ := ih
    obtain ⟨q,r,hq,hr⟩ := Y.poweredMap_degree_dvd fix hm v
    by_cases h : q = p
    · subst q
      refine ⟨b*primeId v,c,by ac_rfl,⟨n+r,?_⟩,hc⟩
      simp only [Y.poweredMap_mul,degree_comp,pow_add]
      exact mul_dvd_mul hn hr
    · have hq' : q.Coprime p := (Nat.coprime_primes hq hp).mpr h
      refine ⟨b,c*primeId v,mul_assoc ..,⟨n,hn⟩,?_⟩
      simp only [Y.poweredMap_mul,degree_comp]
      exact hc.mul_left ((hq'.pow_left r).of_dvd_left hr)

/-- A common finite branch locus, in codimension one, for *all* ideals.
Neither the number of generators nor their degrees are bounded in advance. -/
theorem finite_powered_branch (hm : 0 < m) : (⋃ a : Id K, branch (Y.poweredMap fix a)).Finite := by
  have := Y.normalMap_finite x
  let π := Y.normalProjection x ≫ pullback.snd Y.π (genericMap K L)
  have := Y.normalProjection_finite x
  refine finite_branch_family π (normalVariety_integrallyClosed _) _ (Y.poweredMap_one fix)
    (Y.poweredMap_mul fix) (Y.poweredMap_degree_pos fix) (Y.poweredMap_split fix hm) ?_
  intro N hN
  obtain ⟨v,p,e,hp,hc,hv⟩ := exists_norm_power_avoiding K hN
  obtain ⟨r,d,_,hd,he⟩ := Y.poweredMap_prime fix hm v
  rw [hv,← pow_mul] at hd
  exact ⟨_,_,_,hp,hc,hd,he⟩

#print axioms poweredMap_prime
#print axioms poweredMap_split
#print axioms finite_powered_branch
end Model
end TorsionFields.Geometry
