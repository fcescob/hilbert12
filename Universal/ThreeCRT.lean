import Universal.ThreeIntegers
import Universal.ThreeEuclidean
import Universal.ThreeUnits
import Universal.ThreeResidues

/-! Concrete CRT and the unit kernel of the two independent ray coordinates at p. -/
noncomputable section
namespace TorsionFields.Five
open NumberField
open scoped Classical

def crt : 𝓞 K →+* ZMod p × ZMod p := coord.comp integerEquiv.symm.toRingHom

@[simp] lemma crt_realize (a : Zsqrtd 3) : crt (realize a) = coord a := by
  change coord (integerEquiv.symm (integerEquiv a)) = _
  rw [RingEquiv.symm_apply_apply]

lemma crt_onto : Function.Surjective crt := coord_surjective.comp integerEquiv.symm.surjective

lemma crt_eq_zero_iff (z : 𝓞 K) : crt z = 0 ↔ z ∈ spanP := by
  obtain ⟨a,rfl⟩ := realize_surjective z
  rw [crt_realize,coord_eq_zero_iff,spanP,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,rfl⟩
    rw [map_mul,map_natCast]
    exact dvd_mul_right _ _
  rintro ⟨b,hb⟩
  obtain ⟨b,rfl⟩ := realize_surjective b
  exact ⟨b,realize_injective (by rw [map_mul,map_natCast,hb])⟩

lemma crt_eq_iff (a b : 𝓞 K) : crt a = crt b ↔ a-b ∈ spanP := by
  rw [← crt_eq_zero_iff,map_sub]
  exact sub_eq_zero.symm

lemma spanP_radical : spanP.radical = spanP := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro z ⟨n,h⟩
  rw [← crt_eq_zero_iff,map_pow] at h
  exact (crt_eq_zero_iff z).mp (IsReduced.eq_zero _ ⟨n,h⟩)

lemma crt_isUnit (a : 𝓞 K) : IsUnit (crt a) ↔ IsUnit (Ideal.Quotient.mk spanP a) := by
  rw [isUnit_iff_exists_inv,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨b,rfl⟩ := crt_onto z
    refine ⟨Ideal.Quotient.mk spanP b,?_⟩
    rw [← map_mul,← map_one (Ideal.Quotient.mk _),Ideal.Quotient.eq,← crt_eq_iff,map_mul,map_one,h]
  · rintro ⟨z,h⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul,← map_one (Ideal.Quotient.mk _),Ideal.Quotient.eq,← crt_eq_iff,map_mul,map_one] at h
    exact ⟨_,h⟩

lemma crt_coprime (a : 𝓞 K) : IsUnit (crt a) ↔ Ideal.span {a} ⊔ spanP = ⊤ := by
  let q := Ideal.Quotient.mk spanP
  rw [crt_isUnit,← Ideal.span_singleton_eq_top,← Set.image_singleton,← Ideal.map_span,
    ← Ideal.comap_eq_top_iff (f := q),Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
  change Ideal.span {a} ⊔ RingHom.ker (Ideal.Quotient.mk spanP) = ⊤ ↔ _
  rw [Ideal.mk_ker]

lemma crt_prime (a : Zsqrtd 3) (ha : a.norm.natAbs = 11) :
    (above11 a).IsPrime ∧ (above11 a).absNorm = 11 := by
  have hn : (above11 a).absNorm = 11 := by
    rw [above11,Ideal.absNorm_span_singleton,norm_realize,ha]
  exact ⟨Ideal.isPrime_of_irreducible_absNorm (hn.symm ▸ (Nat.prime_iff.mp (by decide : Nat.Prime 11)).irreducible),hn⟩

def PrimeElements : Submonoid (𝓞 K) where
  carrier := {a | IsUnit (crt a)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq,map_mul]; exact IsUnit.mul hx hy

lemma primeElem_unit (a : PrimeElements) : IsUnit (crt a.val) := a.property
lemma primeElem_ne (a : PrimeElements) : a.val ≠ 0 := by
  rintro h
  exact (primeElem_unit a).ne_zero (by rw [h,map_zero])

abbrev Code := (ZMod p)ˣ × rootsOfUnity 3 (ZMod p)

def code : PrimeElements →* Code where
  toFun a := ⟨((Prod.isUnit_iff.mp (primeElem_unit a)).1.mul
    (Prod.isUnit_iff.mp (primeElem_unit a)).2).unit,
    rootsOfUnity.mkOfPowEq _ (residueChar_cube (primeElem_unit a))⟩
  map_one' := by
    apply Prod.ext
    · apply Units.ext
      change (crt 1).1 * (crt 1).2 = 1
      rw [map_one]; rfl
    · apply rootsOfUnity.coe_injective
      change residueChar (crt 1) = 1
      simp [residueChar]
  map_mul' a b := by
    apply Prod.ext
    · apply Units.ext
      change (crt (a.val*b.val)).1 * (crt (a.val*b.val)).2 =
        ((crt a.val).1*(crt a.val).2) * ((crt b.val).1*(crt b.val).2)
      rw [map_mul]
      exact mul_mul_mul_comm _ _ _ _
    · apply rootsOfUnity.coe_injective
      change residueChar (crt (a.val*b.val)) = residueChar (crt a.val) * residueChar (crt b.val)
      rw [map_mul,residueChar_mul]

lemma code_norm (a : PrimeElements) : (code a).1.val = (crt a.val).1 * (crt a.val).2 := rfl
lemma code_char (a : PrimeElements) : (code a).2.val.val = residueChar (crt a.val) := rfl

lemma code_invariant (a : PrimeElements) : code a = 1 ↔ ∃ u : (𝓞 K)ˣ, crt u.val = crt a.val := by
  have hi : code a = 1 ↔ ∃ u : (Zsqrtd 3)ˣ, coord u.val = crt a.val := by
    rw [coord_unit_iff]
    exact ⟨fun h => ⟨by rw [← code_norm,h]; rfl,by rw [← code_char,h]; rfl⟩,
      fun h => Prod.ext (Units.ext h.1) (rootsOfUnity.coe_injective h.2)⟩
  rw [hi]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨Units.map realize.toMonoidHom u,(crt_realize u.val).trans hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨Units.map integerEquiv.symm.toMonoidHom u,hu⟩

/-- The two principal primes of norm eleven. -/
def elmPlus : PrimeElements := ⟨realize plus11,by
  change IsUnit (crt _); rw [crt_realize]; exact coord_plus11_unit⟩
def elmMinus : PrimeElements := ⟨realize minus11,by
  change IsUnit (crt _); rw [crt_realize]; exact coord_minus11_unit⟩

lemma code_generators (g : Code) : ∃ a b : ℕ, code (elmPlus ^ a * elmMinus ^ b) = g := by
  obtain ⟨a,b,hn,hc⟩ := exists_plus11_minus11_powers g.1.val g.2.val.val g.1.ne_zero
    ((mem_rootsOfUnity' _ _).mp g.2.property)
  have he : crt (elmPlus ^ a * elmMinus ^ b : PrimeElements).val = coord plus11 ^ a * coord minus11 ^ b := by
    change crt ((realize plus11)^a * (realize minus11)^b) = _
    rw [map_mul,map_pow,map_pow,crt_realize,crt_realize]
  refine ⟨a,b,Prod.ext (Units.ext ?_) (rootsOfUnity.coe_injective ?_)⟩
  · rw [code_norm,he]; exact hn
  · change (code (elmPlus ^ a * elmMinus ^ b)).2.val.val = g.2.val.val
    rw [code_char,he]; exact hc

end TorsionFields.Five
