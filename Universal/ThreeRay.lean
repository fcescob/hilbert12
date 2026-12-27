import Universal.ThreeCRT
import Universal.Artin
import DivisionPoints.RayGroup.Density

/-! The two-prime presentation in §9, in the same signed ideal class group as
Nyll reciprocity (no assumptions on a numerical class-group computation). -/
noncomputable section
namespace TorsionFields.Five
open NumberField Hilbert12 DivisionPoints.RayGroup
open scoped Classical

def conductor : Modulus K := ⟨spanP,spanP_ne_bot,∅⟩

def principalIdeal : PrimeElements →* PrimeTo conductor where
  toFun a := ⟨Ideal.span {a.val},Ideal.span_singleton_eq_bot.not.mpr (primeElem_ne a),
    (crt_coprime _).mp (primeElem_unit a)⟩
  map_one' := Subtype.ext (by change Ideal.span {(1:𝓞 K)} = 1; simp)
  map_mul' a b := Subtype.ext (Ideal.span_singleton_mul_span_singleton a.val b.val).symm

def residueClass := (idealClass conductor).comp principalIdeal

lemma residueClass_onto : Function.Surjective residueClass := by
  have : IsPrincipalIdealRing (𝓞 K) := integers_pid realize_surjective
  intro g
  obtain ⟨P,rfl⟩ := idealClass_surjective_exact conductor g
  let a := Submodule.IsPrincipal.generator P.val
  have ha : Ideal.span {a} = P.val := Ideal.span_singleton_generator P.val
  have h : IsUnit (crt a) := (crt_coprime _).mpr (ha.symm ▸ P.2.2)
  exact ⟨⟨a,h⟩,congrArg (idealClass conductor) (show principalIdeal _ = P from Subtype.ext ha)⟩

lemma crt_congruent (a : 𝓞 K) : RayCongruentOne conductor (a:K) ↔ a ≠ 0 ∧ crt a = 1 := by
  rw [rayCongruentOne_iff,rayData_apply,Prod.ext_iff]
  have he : (fun v : ↥conductor.realPlaces => SignType.sign (v.val (a:K))) = 1 := by
    funext v
    exact (Finset.notMem_empty _ v.property).elim
  simp only [Prod.fst_one,Prod.snd_one,he,and_true]
  rw [← map_one (Ideal.Quotient.mk conductor.finite),Ideal.Quotient.eq,← map_one crt,crt_eq_iff]
  rfl

lemma residueClass_eq_one (a : PrimeElements) : residueClass a = 1 ↔ code a = 1 := by
  rw [code_invariant]
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩ := exists_span_eq_of_idealClass_eq_one (principalIdeal a) h
    have he := ((crt_congruent b).mp hb).2
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (show Ideal.span {a.val} = Ideal.span {b} from hb')
    refine ⟨u⁻¹,?_⟩
    have h' : a.val = b * (u⁻¹ : (𝓞 K)ˣ).val := by rw [← hu,mul_assoc,Units.mul_inv,mul_one]
    rw [h',map_mul,he,one_mul]
  · rintro ⟨u,hu⟩
    let b := a.val * (u⁻¹ : (𝓞 K)ˣ).val
    have hb : RayCongruentOne conductor (b:K) := by
      refine (crt_congruent _).mpr ⟨mul_ne_zero (primeElem_ne a) (Units.ne_zero _),?_⟩
      rw [show b = _ from rfl,map_mul,← hu,← map_mul,Units.mul_inv,map_one]
    exact idealClass_eq_one_of_span (principalIdeal a) hb
      (Ideal.span_singleton_eq_span_singleton.mpr ⟨u⁻¹,rfl⟩)

lemma residueClass_eq_iff (a b : PrimeElements) : residueClass a = residueClass b ↔ code a = code b := by
  obtain ⟨c,hc⟩ := residueClass_onto (residueClass b)⁻¹
  have hb : code b * code c = 1 := by
    rw [← map_mul,← residueClass_eq_one,map_mul,hc,mul_inv_cancel]
  have hr : residueClass a = residueClass b ↔ residueClass (a*c) = 1 := by
    rw [map_mul,hc,mul_inv_eq_one]
  rw [hr,residueClass_eq_one,map_mul,← hb,mul_left_inj]

lemma code_onto : Function.Surjective code := by
  intro g
  obtain ⟨a,b,h⟩ := code_generators g
  exact ⟨_,h⟩

def rayEquiv : RayClass conductor ≃* Code where
  toFun g := code (Function.surjInv residueClass_onto g)
  invFun v := residueClass (Function.surjInv code_onto v)
  left_inv g := by
    refine Eq.trans ?_ (Function.surjInv_eq residueClass_onto g)
    exact (residueClass_eq_iff _ _).mpr (Function.surjInv_eq code_onto _)
  right_inv v := by
    refine Eq.trans ?_ (Function.surjInv_eq code_onto v)
    exact (residueClass_eq_iff _ _).mp (Function.surjInv_eq residueClass_onto _)
  map_mul' g h := by
    rw [← map_mul code]
    exact (residueClass_eq_iff _ _).mp ((Function.surjInv_eq residueClass_onto _).trans
      ((map_mul residueClass _ _).trans (congrArg₂ (· * ·)
        (Function.surjInv_eq residueClass_onto g) (Function.surjInv_eq residueClass_onto h))).symm)

lemma rayEquiv_class (a : PrimeElements) : rayEquiv (residueClass a) = code a :=
  (residueClass_eq_iff _ _).mp (Function.surjInv_eq residueClass_onto _)

theorem ray_generators (g : RayClass conductor) :
    ∃ a b : ℕ, residueClass elmPlus ^ a * residueClass elmMinus ^ b = g := by
  obtain ⟨a,b,h⟩ := code_generators (rayEquiv g)
  refine ⟨a,b,rayEquiv.injective ?_⟩
  rw [← map_pow,← map_pow,← map_mul,rayEquiv_class,h]

lemma prime_plus : (principalIdeal elmPlus).val.IsPrime ∧ (principalIdeal elmPlus).val.absNorm = 11 :=
  crt_prime plus11 (by decide)
lemma prime_minus : (principalIdeal elmMinus).val.IsPrime ∧ (principalIdeal elmMinus).val.absNorm = 11 :=
  crt_prime minus11 (by decide)

end TorsionFields.Five
